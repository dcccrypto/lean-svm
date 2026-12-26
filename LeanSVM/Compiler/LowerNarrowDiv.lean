import LeanSVM.Compiler.LowerABIOrdinary
import LeanSVM.Compiler.LowerNarrowMask
import LeanSVM.Verify.Hygiene

/-!
Division and remainder below 64 bits, on operands that a register fact shows to be narrow (lean-svm#263).

The compiler does not mask an operand that is narrow already, and it divides `UInt32` values with the
32-bit instruction. `LowerArithmetic.checkArithmeticDiamond` reads one shape only, in which both operands
are masked in front of the zero test. The checker here takes the facts that hold at the node:

* a mask is either a statement in front of its use or a fact about the register;
* `div64` and `mod64` need a numerator with a mask, `div32` and `mod32` cut it themselves.
-/

namespace LeanSVM.Compiler.LowerABIEndToEnd.NarrowDiv

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.LowerSource
open LeanSVM.Compiler.LowerSemantics LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerIRBridge LeanSVM.Compiler.LowerCertificate
open LeanSVM.Compiler.LowerValue LeanSVM.Compiler.LowerHelperABI
open LeanSVM.Compiler.LowerArithmetic LeanSVM.Compiler.LowerRegFacts

attribute [local instance] instDecidableEqVarRep instDecidableEqMonoCode

/-! ## Masking one register -/

/-- How `d` comes to hold `s &&& mask`: it is `s`, and a fact says that `s` is narrow; or by an `and` with
a register that holds the mask, which is set right before it or which a fact knows. -/
inductive MaskBy where
  | fact
  | const (m : VReg)
  | reg (m : VReg)
  deriving DecidableEq

def MaskBy.stmts (w : MaskBy) (d s : VReg) (mask : UInt64) : List Stmt :=
  match w with
  | .fact => []
  | .const m => [.constImm m mask, .binOp .and64 d s m]
  | .reg m => [.binOp .and64 d s m]

def MaskBy.writes (w : MaskBy) (d : VReg) : List VReg :=
  match w with
  | .fact => []
  | .const m => [m, d]
  | .reg _ => [d]

def MaskBy.ok (w : MaskBy) (fs : List RegFact) (d s : VReg) (mask : UInt64) : Bool :=
  match w with
  | .fact => d == s && hasMask fs s mask
  | .const m => m != s
  | .reg m => decide (RegFact.eqImm m mask ∈ fs)

/-- What `ok` says of a state in which the facts hold. -/
def MaskBy.Good (w : MaskBy) (st : IRState) (d s : VReg) (mask : UInt64) : Prop :=
  match w with
  | .fact => d = s ∧ st.vregs s &&& mask = st.vregs s
  | .const m => m ≠ s
  | .reg m => st.vregs m = mask

theorem MaskBy.ok_sound {w : MaskBy} {fs : List RegFact} {st : IRState} {d s : VReg} {mask : UInt64}
    (hf : FactsHold fs st) (h : w.ok fs d s mask = true) : w.Good st d s mask := by
  cases w with
  | fact =>
    obtain ⟨hd, hm⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨eq_of_beq hd, hasMask_sound hf hm⟩
  | const m => exact bne_iff_ne.mp h
  | reg m => exact hf _ (of_decide_eq_true h)

theorem MaskBy.alu (w : MaskBy) (d s : VReg) (mask : UInt64) :
    ∀ x ∈ w.stmts d s mask, LowerScalar.isAlu x = true := by
  intro x hx
  cases w
  all_goals simp only [MaskBy.stmts, List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl
    all_goals rfl
  · subst hx
    rfl

theorem MaskBy.run {w : MaskBy} {st : IRState} {d s : VReg} {mask : UInt64}
    (h : w.Good st d s mask) :
    ∃ st', evalIRStmts (w.stmts d s mask) st = some st' ∧ Writes (w.writes d) st st' ∧
      st'.vregs d = st.vregs s &&& mask := by
  cases w with
  | fact =>
    obtain ⟨rfl, hm⟩ := h
    exact ⟨st, rfl, .refl _ _, hm.symm⟩
  | const m =>
    have hms : m ≠ s := h
    refine ⟨(st.setVReg m mask).setVReg d (st.vregs s &&& mask), ?_, ?_, ?_⟩
    · have h1 : evalIRStmt (.constImm m mask) st = some (st.setVReg m mask) := rfl
      simp [MaskBy.stmts, evalIRStmts, h1, eval_and64, Ne.symm hms]
    · exact (Writes.set (by simp [MaskBy.writes]) _).trans (Writes.set (by simp [MaskBy.writes]) _)
    · exact IRState.setVReg_same ..
  | reg m =>
    have hm : st.vregs m = mask := h
    refine ⟨st.setVReg d (st.vregs s &&& mask), ?_, ?_, ?_⟩
    · simp [MaskBy.stmts, evalIRStmts, eval_and64, hm]
    · exact Writes.set (by simp [MaskBy.writes]) _
    · exact IRState.setVReg_same ..

/-- A register that is not written keeps its value. -/
theorem Writes.keep {ws : List VReg} {a b : IRState} (h : Writes ws a b) {r : VReg} (hr : r ∉ ws) :
    b.vregs r = a.vregs r := by
  have hm : (VarRep.reg r).Matches b (.scalar (a.vregs r)) := by
    refine h.matches (rep := .reg r) (v := .scalar (a.vregs r)) (fun w hw => ?_) rfl
    have : w ≠ r := fun e => hr (e ▸ hw)
    simpa [avoids] using this
  exact hm

/-! ## The plan -/

/-- Registers and blocks of one division or remainder: the zero test on the masked divisor `eD`, the
block of a zero divisor, the block that divides, and the block where both meet. -/
structure Plan where
  isDiv : Bool
  mask : UInt64
  is32 : Bool
  rNum : VReg
  rDen : VReg
  eD : VReg
  denBy : MaskBy
  numBy : MaskBy
  rZ : VReg
  rRes : VReg
  rOut : VReg
  bZ : BlockId
  bN : BlockId
  bJ : BlockId
  swapped : Bool

def Plan.pre (p : Plan) : List Stmt := p.denBy.stmts p.eD p.rDen p.mask

def Plan.guard (p : Plan) : Term :=
  if p.swapped then .brCmpImm .ne p.eD 0 p.bN #[] p.bZ #[]
  else .brCmpImm .eq p.eD 0 p.bZ #[] p.bN #[]

/-- `a / 0 = 0` and `a % 0 = a`. -/
def Plan.zStmts (p : Plan) : List Stmt :=
  if p.isDiv then [.constImm p.rZ 0] else p.numBy.stmts p.rZ p.rNum p.mask

def Plan.zWrites (p : Plan) : List VReg :=
  if p.isDiv then [p.rZ] else p.numBy.writes p.rZ

def Plan.nzOp (p : Plan) : BinOp :=
  match p.is32, p.isDiv with
  | false, true => .div64
  | false, false => .mod64
  | true, true => .div32
  | true, false => .mod32

/-- Every register that the diamond may write. -/
def Plan.written (p : Plan) : List VReg := p.denBy.writes p.eD ++ p.zWrites ++ [p.rRes, p.rOut]

/-- The operands are masked where the operation needs it, and nothing in front of a use overwrites it. -/
def Plan.regsOk (p : Plan) (fs : List RegFact) : Bool :=
  p.denBy.ok fs p.eD p.rDen p.mask &&
  !(p.denBy.writes p.eD).contains p.rNum &&
  (if p.is32 then p.mask == 0xFFFFFFFF else hasMask fs p.rNum p.mask) &&
  (p.isDiv || (p.numBy.ok fs p.rZ p.rNum p.mask &&
    match p.numBy with
    | .reg m => !(p.denBy.writes p.eD).contains m
    | _ => true))

/-- The blocks that the plan describes. -/
def Plan.shapeOk (p : Plan) (n s : LowerNode) (b0 zb nb jb : Block) : Bool :=
  decide (b0.stmts.toList.drop n.irLoc.stmtIdx = p.pre ∧ b0.term = p.guard ∧ zb.params = #[] ∧
    zb.stmts.toList = p.zStmts ∧ zb.term = .jmp p.bJ #[p.rZ] ∧ nb.params = #[] ∧
    nb.stmts.toList = [.binOp p.nzOp p.rRes p.rNum p.eD] ∧ nb.term = .jmp p.bJ #[p.rRes] ∧
    jb.params = #[p.rOut] ∧ s.irLoc = ⟨n.irLoc.helperLabel?, p.bJ, 0⟩)

/-- Which mask a statement list is, with the register that it masks. `d` is the result if there is none. -/
def peekMask (d : VReg) : List Stmt → MaskBy × VReg
  | [.constImm m _, .binOp _ _ s _] => (.const m, s)
  | [.binOp _ _ s m] => (.reg m, s)
  | _ => (.fact, d)

/-- A plan guessed from the blocks. `shapeOk` and `regsOk` check every part of it. -/
def guess (e : UInt64 × Bool) (pre zs ns : List Stmt) (zt : Term) (out : List VReg) (eD : VReg)
    (bZ bN bJ : BlockId) (sw : Bool) : Plan :=
  let (is32, res, num) := match ns with
    | [.binOp op d l _] => (op.is32, d, l)
    | _ => (false, 0, 0)
  let z := match zt with
    | .jmp _ args => args[0]?.getD 0
    | _ => 0
  let den := peekMask eD pre
  { isDiv := e.2, mask := e.1, is32, rNum := num, rDen := den.2, eD, denBy := den.1,
    numBy := (peekMask z zs).1, rZ := z, rRes := res, rOut := out.headD 0, bZ, bN, bJ, swapped := sw }

/-- What an accepted plan says of the program and of the facts. -/
structure Plan.Facts (ctx : LowerCtx) (n s : LowerNode) (fs : List RegFact) (p : Plan) : Prop where
  func : ∃ f, n.irLoc.func? ctx.target = some f ∧
    (∃ b0, findBlock? f.blocks.toList n.irLoc.blockId = some b0 ∧
      b0.stmts.toList.drop n.irLoc.stmtIdx = p.pre ∧ b0.term = p.guard) ∧
    (∃ zb, findBlock? f.blocks.toList p.bZ = some zb ∧ zb.params = #[] ∧
      zb.stmts.toList = p.zStmts ∧ zb.term = .jmp p.bJ #[p.rZ]) ∧
    (∃ nb, findBlock? f.blocks.toList p.bN = some nb ∧ nb.params = #[] ∧
      nb.stmts.toList = [.binOp p.nzOp p.rRes p.rNum p.eD] ∧ nb.term = .jmp p.bJ #[p.rRes]) ∧
    (∃ jb, findBlock? f.blocks.toList p.bJ = some jb ∧ jb.params = #[p.rOut])
  loc : s.irLoc = ⟨n.irLoc.helperLabel?, p.bJ, 0⟩
  regs : p.regsOk fs = true

def extract (ctx : LowerCtx) (n s : LowerNode) (fs : List RegFact) (e : UInt64 × Bool) : Option Plan := do
  let f ← n.irLoc.func? ctx.target
  let b0 ← findBlock? f.blocks.toList n.irLoc.blockId
  let (bZ, bN, eD, sw) ← zeroGuard? b0.term
  let zb ← findBlock? f.blocks.toList bZ
  let nb ← findBlock? f.blocks.toList bN
  let jb ← findBlock? f.blocks.toList s.irLoc.blockId
  let p := guess e (b0.stmts.toList.drop n.irLoc.stmtIdx) zb.stmts.toList nb.stmts.toList zb.term
    jb.params.toList eD bZ bN s.irLoc.blockId sw
  if p.shapeOk n s b0 zb nb jb && p.regsOk fs then some p else none

theorem extract_sound {ctx : LowerCtx} {n s : LowerNode} {fs : List RegFact} {e : UInt64 × Bool}
    {p : Plan} (h : extract ctx n s fs e = some p) :
    p.Facts ctx n s fs ∧ p.isDiv = e.2 ∧ p.mask = e.1 := by
  simp only [extract, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, b0, hb0, ⟨bZ, bN, eD, sw⟩, _, zb, hz, nb, hn, jb, hj, h⟩ := h
  dsimp only at hz hn h
  split at h
  next hok =>
    obtain ⟨hs, hr⟩ := Bool.and_eq_true_iff.mp hok
    simp only [Plan.shapeOk, decide_eq_true_eq] at hs
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hs
    injection h with hp
    subst hp
    exact ⟨⟨⟨f, hf, ⟨b0, hb0, h1, h2⟩, ⟨zb, hz, h3, h4, h5⟩, ⟨nb, hn, h6, h7, h8⟩, ⟨jb, hj, h9⟩⟩, h10, hr⟩,
      rfl, rfl⟩
  next => contradiction

/-! ## Running the diamond -/

theorem guard_eval (p : Plan) (st : IRState) :
    evalIRTerm p.guard st =
      if st.vregs p.eD = 0 then .jump p.bZ #[] else .jump p.bN #[] := by
  have h0 : signExt32 0 = 0 := rfl
  unfold Plan.guard
  cases p.swapped
  all_goals simp [evalIRTerm, CmpOp.evalU64, h0]

private theorem low32 (a : UInt64) : (a &&& 0xFFFFFFFF).toNat = a.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

private theorem cut32 (a : UInt64) : (a &&& 0xFFFFFFFF).toUInt32 = a.toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt64.toNat_toUInt32, UInt64.toNat_toUInt32, low32, Nat.mod_mod]

private theorem cut32_ne {b : UInt64} (h : b &&& 0xFFFFFFFF ≠ 0) : b.toUInt32 ≠ 0 := by
  intro e
  apply h
  have e := congrArg UInt32.toNat e
  rw [UInt64.toNat_toUInt32] at e
  apply UInt64.toNat_inj.mp
  rw [low32]
  exact e

private theorem div32_word (a b : UInt64) :
    (a.toUInt32 / b.toUInt32).toUInt64 = (a &&& 0xFFFFFFFF) / (b &&& 0xFFFFFFFF) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_div, low32, low32, UInt32.toNat_toUInt64, UInt32.toNat_div, UInt64.toNat_toUInt32,
    UInt64.toNat_toUInt32]

private theorem mod32_word (a b : UInt64) :
    (a.toUInt32 % b.toUInt32).toUInt64 = (a &&& 0xFFFFFFFF) % (b &&& 0xFFFFFFFF) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, low32, low32, UInt32.toNat_toUInt64, UInt32.toNat_mod, UInt64.toNat_toUInt32,
    UInt64.toNat_toUInt32]

/-- The dividing statement, on a divisor that is not zero. -/
theorem eval_op (p : Plan) {st : IRState} {a b : UInt64} (ha : st.vregs p.rNum = a)
    (hb : st.vregs p.eD = b &&& p.mask) (hd : st.vregs p.eD ≠ 0)
    (hnum : if p.is32 then p.mask = 0xFFFFFFFF else a &&& p.mask = a) :
    evalIRStmt (.binOp p.nzOp p.rRes p.rNum p.eD) st =
      some (st.setVReg p.rRes (opFn p.mask p.isDiv a b)) := by
  have hd' := hd
  rw [hb] at hd'
  cases h32 : p.is32
  · simp only [h32, Bool.false_eq_true, ite_false] at hnum
    cases hdiv : p.isDiv
    · simp only [Plan.nzOp, h32, hdiv]
      rw [eval_mod64 _ _ _ _ hd, ha, hb]
      simp [opFn, hnum]
    · simp only [Plan.nzOp, h32, hdiv]
      rw [eval_div64 _ _ _ _ hd, ha, hb]
      simp [opFn, hnum]
  · simp only [h32, ite_true] at hnum
    rw [hnum] at hb hd'
    have hne := cut32_ne hd'
    have hz : (st.vregs p.eD).toUInt32 = b.toUInt32 := by rw [hb, cut32]
    have hbeq : (b.toUInt32 == 0) = false := by simpa using hne
    cases hdiv : p.isDiv
    · simp only [Plan.nzOp, h32, hdiv]
      have h1 : (BinOp.mod32 == BinOp.div64) = false := rfl
      have h2 : (BinOp.mod32 == BinOp.mod64) = false := rfl
      have hv : evalBinOp .mod32 a (st.vregs p.eD) = opFn 0xFFFFFFFF false a b := by
        change (if (st.vregs p.eD).toUInt32 == 0 then (0 : UInt32)
          else a.toUInt32 % (st.vregs p.eD).toUInt32).toUInt64 = _
        rw [hz, hbeq]
        exact mod32_word a b
      simp [evalIRStmt, h1, h2, hz, hne, ha, hv, hnum]
    · simp only [Plan.nzOp, h32, hdiv]
      have h1 : (BinOp.div32 == BinOp.div64) = false := rfl
      have h2 : (BinOp.div32 == BinOp.mod64) = false := rfl
      have hv : evalBinOp .div32 a (st.vregs p.eD) = opFn 0xFFFFFFFF true a b := by
        change (if (st.vregs p.eD).toUInt32 == 0 then (0 : UInt32)
          else a.toUInt32 / (st.vregs p.eD).toUInt32).toUInt64 = _
        rw [hz, hbeq]
        exact div32_word a b
      simp [evalIRStmt, h1, h2, hz, hne, ha, hv, hnum]

/-- No place that the diamond leaves is one where a pending inline return resumes. -/
def checkGuards (ctx : LowerCtx) (n : LowerNode) (p : Plan) : Bool :=
  (checkSliceGuard ctx n.kont.site n.irLoc p.pre.length &&
    pendingNotAt ctx n.kont.site { n.irLoc with stmtIdx := n.irLoc.stmtIdx + p.pre.length }) &&
    (checkSliceGuard ctx n.kont.site ⟨n.irLoc.helperLabel?, p.bZ, 0⟩ p.zStmts.length &&
      pendingNotAt ctx n.kont.site ⟨n.irLoc.helperLabel?, p.bZ, 0 + p.zStmts.length⟩) &&
    checkSliceGuard ctx n.kont.site ⟨n.irLoc.helperLabel?, p.bN, 0⟩ 2

theorem Plan.z_alu (p : Plan) : ∀ x ∈ p.zStmts, LowerScalar.isAlu x = true := by
  intro x hx
  unfold Plan.zStmts at hx
  split at hx
  · have hx : x = .constImm p.rZ 0 := by simpa using hx
    subst hx
    rfl
  · exact p.numBy.alu _ _ _ x hx

/-- The block of a zero divisor leaves the result in `rZ`. -/
theorem Plan.z_run (p : Plan) {st : IRState} {a b : UInt64} (ha : st.vregs p.rNum = a)
    (hz : b &&& p.mask = 0) (hnum : p.isDiv = false → p.numBy.Good st p.rZ p.rNum p.mask) :
    ∃ st', evalIRStmts p.zStmts st = some st' ∧ Writes p.zWrites st st' ∧
      st'.vregs p.rZ = opFn p.mask p.isDiv a b := by
  cases hdiv : p.isDiv
  · obtain ⟨st', he, hw, hv⟩ := MaskBy.run (hnum hdiv)
    refine ⟨st', by simpa [Plan.zStmts, hdiv] using he, by simpa [Plan.zWrites, hdiv] using hw, ?_⟩
    rw [hv, ha]
    simp [opFn, hz]
  · refine ⟨st.setVReg p.rZ 0, by simp [Plan.zStmts, hdiv, evalIRStmts, evalIRStmt], ?_, ?_⟩
    · exact Writes.set (by simp [Plan.zWrites, hdiv]) _
    · rw [IRState.setVReg_same]
      simp [opFn, hz]

theorem diamond_run (p : Plan) (ctx : LowerCtx) (n : LowerNode) (fs : List RegFact) (ic : IRCursor)
    (b0 zb nb jb : Block)
    (hb0 : findBlock? ic.func.blocks.toList ic.bid = some b0) (hs : ic.stmts = p.pre)
    (hterm : b0.term = p.guard)
    (hz : findBlock? ic.func.blocks.toList p.bZ = some zb) (hzp : zb.params = #[])
    (hzs : zb.stmts.toList = p.zStmts) (hzt : zb.term = .jmp p.bJ #[p.rZ])
    (hn : findBlock? ic.func.blocks.toList p.bN = some nb) (hnp : nb.params = #[])
    (hns : nb.stmts.toList = [.binOp p.nzOp p.rRes p.rNum p.eD])
    (hnt : nb.term = .jmp p.bJ #[p.rRes])
    (hj : findBlock? ic.func.blocks.toList p.bJ = some jb) (hjp : jb.params = #[p.rOut])
    (hreg : p.regsOk fs = true) (hfacts : FactsHold fs ic.st)
    (hloc : n.irLoc.AtCursor ctx.target ic) (hg : checkGuards ctx n p = true) :
    ∃ ic' : IRCursor, ScopedSegs ctx n.kont.site ic ic' ∧ ic'.func = ic.func ∧ ic'.bid = p.bJ ∧
      ic'.stmts = jb.stmts.toList ∧ ic'.env = ic.env ∧ Writes p.written ic.st ic'.st ∧
      ic'.st.vregs p.rOut = opFn p.mask p.isDiv (ic.st.vregs p.rNum) (ic.st.vregs p.rDen) := by
  simp only [checkGuards, Bool.and_eq_true] at hg
  obtain ⟨⟨⟨hpreGuard, htermGuard⟩, hzGuard, hzTerm⟩, hnGuard⟩ := hg
  simp only [Plan.regsOk, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at hreg
  obtain ⟨⟨⟨hden, hkeep⟩, hnum⟩, hzero⟩ := hreg
  -- the mask of the divisor
  obtain ⟨st1, he1, hw1, hD⟩ := MaskBy.run (MaskBy.ok_sound hfacts hden)
  have hN : st1.vregs p.rNum = ic.st.vregs p.rNum := Writes.keep hw1 hkeep
  let c1 : IRCursor := { ic with stmts := [], st := st1 }
  have hs' : ic.stmts = p.pre ++ [] := by simpa using hs
  have hseg : ScopedSegs ctx n.kont.site ic c1 :=
    ⟨LowerScalar.segs_of_eval ctx.target p.pre ic [] st1 hs' (p.denBy.alu _ _ _) he1,
      guarded_eval p.pre ic [] st1 n.irLoc hs' (p.denBy.alu _ _ _) he1 hloc hpreGuard⟩
  have hc1loc := advance_loc (d := c1) hloc rfl rfl
    (show c1.stmts = ic.stmts.drop p.pre.length by simp [c1, hs])
  have hw1' : Writes p.written ic.st st1 := hw1.mono (by simp +contextual [Plan.written])
  have hOut : ∀ r ∈ [p.rOut], r ∈ p.written := by simp [Plan.written]
  by_cases hd : st1.vregs p.eD = 0
  · have hev : evalIRTerm b0.term c1.st = .jump p.bZ #[] := by simp [hterm, guard_eval, c1, hd]
    have hst := jump_empty ctx.target c1 b0 zb p.bZ rfl hb0 hev hz hzp
    let c2 : IRCursor := { c1 with bid := p.bZ, stmts := zb.stmts.toList }
    have hc2loc : (IRLoc.mk n.irLoc.helperLabel? p.bZ 0).AtCursor ctx.target c2 :=
      ⟨by simpa only [IRLoc.func?] using hloc.1, rfl, zb, hz, rfl⟩
    have hgood : p.isDiv = false → p.numBy.Good st1 p.rZ p.rNum p.mask := by
      intro hdiv
      simp only [hdiv, Bool.false_eq_true, false_or, Bool.or_eq_true, Bool.and_eq_true] at hzero
      obtain ⟨hok, hreg⟩ := hzero
      have hgood := MaskBy.ok_sound hfacts hok
      cases hby : p.numBy with
      | fact =>
        rw [hby] at hgood
        exact ⟨hgood.1, by rw [hN]; exact hgood.2⟩
      | const m =>
        rw [hby] at hgood
        exact hgood
      | reg m =>
        rw [hby] at hgood hreg
        have hreg : m ∉ p.denBy.writes p.eD := by simpa using hreg
        exact (Writes.keep hw1 hreg).trans hgood
    obtain ⟨st2, he2, hw2, hv2⟩ := p.z_run (st := st1) hN (hD.symm.trans hd) hgood
    let c3 : IRCursor := { c2 with stmts := [], st := st2 }
    have hzs' : c2.stmts = p.zStmts ++ [] := by simpa [c2] using hzs
    have hseg2 : ScopedSegs ctx n.kont.site c2 c3 :=
      ⟨LowerScalar.segs_of_eval ctx.target p.zStmts c2 [] st2 hzs' p.z_alu he2,
        guarded_eval p.zStmts c2 [] st2 _ hzs' p.z_alu he2 hc2loc hzGuard⟩
    have hc3loc := advance_loc (d := c3) hc2loc rfl rfl
      (show c3.stmts = c2.stmts.drop p.zStmts.length by simp [c3, c2, hzs])
    obtain ⟨c4, hjs, hf4, hb4, hs4, he4, hw4, hv4⟩ :=
      jump_out ctx.target c3 zb jb p.bJ p.rZ p.rOut rfl hz hzt hj hjp
    refine ⟨c4, hseg.trans ((ScopedSegs.single_checked htermGuard hc1loc hst).trans
      (hseg2.trans (.single_checked hzTerm hc3loc hjs))), hf4, hb4, hs4, he4, ?_, ?_⟩
    · exact hw1'.trans ((hw2.mono (by simp +contextual [Plan.written])).trans (hw4.mono hOut))
    · exact hv4.trans hv2
  · have hev : evalIRTerm b0.term c1.st = .jump p.bN #[] := by simp [hterm, guard_eval, c1, hd]
    have hst := jump_empty ctx.target c1 b0 nb p.bN rfl hb0 hev hn hnp
    let c2 : IRCursor := { c1 with bid := p.bN, stmts := nb.stmts.toList }
    have hc2loc : (IRLoc.mk n.irLoc.helperLabel? p.bN 0).AtCursor ctx.target c2 :=
      ⟨by simpa only [IRLoc.func?] using hloc.1, rfl, nb, hn, rfl⟩
    have hnum' : if p.is32 then p.mask = 0xFFFFFFFF
        else ic.st.vregs p.rNum &&& p.mask = ic.st.vregs p.rNum := by
      split at hnum
      next h => simpa [h] using hnum
      next h =>
        rw [if_neg h]
        exact hasMask_sound hfacts hnum
    have he2 := eval_op p (st := st1) hN hD hd hnum'
    let c3 : IRCursor := { c2 with
      stmts := []
      st := st1.setVReg p.rRes (opFn p.mask p.isDiv (ic.st.vregs p.rNum) (ic.st.vregs p.rDen)) }
    have hc3loc := advance_loc (d := c3) (count := 1) hc2loc rfl rfl
      (show c3.stmts = c2.stmts.drop 1 by simp [c3, c2, hns])
    have hn0 := slice_guard hnGuard (i := 0) (by decide)
    have hn1 := slice_guard hnGuard (i := 1) (by decide)
    have hplain : isPlainStmt (.binOp p.nzOp p.rRes p.rNum p.eD) = true := rfl
    obtain ⟨c4, hjs, hf4, hb4, hs4, he4, hw4, hv4⟩ :=
      jump_out ctx.target c3 nb jb p.bJ p.rRes p.rOut rfl hn hnt hj hjp
    refine ⟨c4, hseg.trans ((ScopedSegs.single_checked htermGuard hc1loc hst).trans
      ((ScopedSegs.single_checked (by simpa using hn0) hc2loc
        (.plain (s := .binOp p.nzOp p.rRes p.rNum p.eD) (rest := []) hns hplain he2)).trans
        (.single_checked (by simpa using hn1) hc3loc hjs))), hf4, hb4, hs4, he4, ?_, ?_⟩
    · exact hw1'.trans ((Writes.set (by simp [Plan.written]) _).trans (hw4.mono hOut))
    · rw [hv4]
      exact IRState.setVReg_same ..

/-! ## The checker -/

/-- One `UIntN.div` or `UIntN.mod`, checked with facts `fs` that hold at the node. -/
def check (fs : List RegFact) (ctx : LowerCtx) (n : LowerNode) : Bool :=
  n.rule == .arithDiamond && match n.srcCode, n.succs with
  | .letBind dst (.app fn [a0, a1]) body, [j] =>
    (findDecl ctx.source fn).isNone &&
    match ctx.cert.nodes[j]?, arithTable.find? (fun t => t.1 == fn) with
    | some s, some t =>
      match extract ctx n s fs t.2 with
      | none => false
      | some p =>
        checkGuards ctx n p && (decide (ValueRel n.varMap a0 (.reg p.rNum)) &&
        decide (ValueRel n.varMap a1 (.reg p.rDen)) &&
        decide (∃ q ∈ s.varMap, q.1 = dst) && decide (s.srcCode = body) &&
        decide (Flow n s) &&
        decide (∀ q ∈ s.jpMap, q ∈ n.jpMap) &&
        p.written.all (fun r => decide (jpProtected ctx r s.jpMap)) &&
        VarMap.allMem n.varMap s.varMap (fun q kept =>
          if q.1 = dst then decide (q.2 = .reg p.rOut)
          else kept && p.written.all (fun r => avoidsB r q.2)))
    | _, _ => false
  | _, _ => false

theorem check_step {fs : List RegFact} {ctx : LowerCtx} {n : LowerNode} {ks x ms ic cs}
    (h : check fs ctx n = true) (hrel : StateRelWith abiK ctx n ks x ms ic cs)
    (hhere : FactsHold fs ic.st) :
    (∀ y, MonoStep ctx.source ctx.rodata ms (.halted y) →
      ∃ ic' z, IRSegs ctx.target ic ic' ∧ ic'.Ret z.retCode z.finalMem z.finalHost ∧
        ObsEq x y z) ∧
    (∀ code' env' k' mc', MonoStep ctx.source ctx.rodata ms (.running code' env' k' mc') →
      ∃ j ∈ ctx.succsOf n, ∃ n' ks' ic' cs', ctx.cert.nodes[j]? = some n' ∧
        StackSegs ctx.target (ic :: cs) (ic' :: cs') ∧
        StateRelWith abiK ctx n' ks' x (.running code' env' k' mc') ic' cs') := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  split at h
  next dst fn a0 a1 body j hcode hsucc =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨hdecl, h⟩ := h
    split at h
    next s t hs ht =>
      split at h
      · contradiction
      next p hp =>
        obtain ⟨hguard, h⟩ := Bool.and_eq_true_iff.mp h
        simp only [Bool.and_eq_true, decide_eq_true_eq, VarMap.allMem_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨hv0, hv1⟩, hdst⟩, hbody⟩, hdepth⟩, hjps⟩, hprot⟩, hvars⟩ := h
        obtain ⟨⟨⟨f, hf, ⟨b0, hb0, hpre, hterm⟩, ⟨zb, hz, hzp, hzs, hzt⟩, ⟨nb, hn, hnp, hns, hnt⟩,
          ⟨jb, hj, hjp⟩⟩, hloc, hregs⟩, hdiv, hmask⟩ := extract_sound hp
        have hfn : findDecl ctx.source fn = none := Option.isNone_iff_eq_none.mp hdecl
        have hbt := List.find?_some ht
        have hbeq : t.1 = fn := eq_of_beq hbt
        have hprim : ∃ nm, (nm, (p.mask, p.isDiv)) ∈ arithTable ∧ nm = fn := by
          refine ⟨t.1, ?_, hbeq⟩
          rw [hmask, hdiv]
          exact List.mem_of_find?_eq_some ht
        obtain ⟨code, env, k, mc, hms, hc, hk, hd, hF, hB, ⟨blk, hblk, hstmts⟩,
          hm, hh, hsp, hro, hvm, hj'⟩ := hrel
        subst hms
        rw [hc, hcode]
        have hargs : evalAtoms env [a0, a1] =
            some [.scalar (ic.st.vregs p.rNum), .scalar (ic.st.vregs p.rDen)] := by
          obtain ⟨v0, he0, hm0⟩ := value_sound hvm hv0
          obtain ⟨v1, he1, hm1⟩ := value_sound hvm hv1
          rw [OrdinaryLift.Arithmetic.scalar_of_reg hm0] at he0
          rw [OrdinaryLift.Arithmetic.scalar_of_reg hm1] at he1
          simp [evalAtoms, he0, he1]
        have hev : evalRhs ctx.source ctx.rodata env mc (.app fn [a0, a1]) =
            .val (.scalar (opFn p.mask p.isDiv (ic.st.vregs p.rNum) (ic.st.vregs p.rDen))) mc := by
          have := evalPrim_arith (ro := ctx.rodata) (e := (p.mask, p.isDiv)) hprim
            (ic.st.vregs p.rNum) (ic.st.vregs p.rDen) mc
          simp [evalRhs, hargs, hfn, this]
        refine ⟨?_, ?_⟩
        · intro y hstep
          cases hstep
        · intro code' env' k' mc' hstep
          cases hstep with
          | letCall heval => simp [hev] at heval
          | letVal heval =>
            rename_i val
            rw [hev] at heval
            simp only [RhsOut.val.injEq] at heval
            obtain ⟨rfl, rfl⟩ := heval
            have hf1 : ic.func = f := Option.some.inj (hF.symm.trans hf)
            have hb0' : b0 = blk := by
              have h1 : findBlock? f.blocks.toList n.irLoc.blockId = some blk := by
                rw [← hf1, ← hB]
                exact hblk
              exact Option.some.inj (hb0.symm.trans h1)
            subst hb0'
            rw [← hf1] at hz hn hj
            obtain ⟨ic', ⟨hsegs, hguarded⟩, hf', hb', hs', he', hw, hout⟩ :=
              diamond_run p ctx n fs ic b0 zb nb jb hblk (hstmts.trans hpre) hterm hz hzp hzs hzt hn hnp
                hns hnt hj hjp hregs hhere ⟨hF, hB, b0, hblk, hstmts⟩ hguard
            obtain ⟨hwm, hwsp, hwro⟩ := hw.mem
            have hfs : s.irLoc.func? ctx.target = some ic'.func := by
              have : IRLoc.func? ctx.target s.irLoc = IRLoc.func? ctx.target n.irLoc := by
                rw [hloc]
                rfl
              rw [this, hf', hF]
            refine ⟨j, by simp [LowerCtx.succsOf, hsucc], s, ks, ic', cs, hs, StackSegs.of_segs hsegs cs, ?_⟩
            refine ⟨body, env.bind dst _, k, mc, rfl, hbody.symm, (by
              change ABIFramesScoped ctx x (modeOf ctx s.irLoc.helperLabel?) _ s.irLoc.helperLabel? s.kont k ks cs
              rw [hloc, hdepth.1]
              exact ABIFramesScoped.transport hk hguarded), hdepth.depth hd, hfs, ?_,
              ⟨jb, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [hloc, hb']
            · rw [hf', hb']
              exact hj
            · rw [hs', hloc]
              rfl
            · rw [hwm]
              exact hm
            · rw [he']
              exact hh
            · rw [hwsp]
              exact hsp
            · rw [hwro]
              exact hro
            · intro q hq
              have hpv := hvars q hq
              by_cases hq1 : q.1 = dst
              · simp only [hq1, ↓reduceIte, decide_eq_true_eq] at hpv
                refine ⟨.scalar (opFn p.mask p.isDiv (ic.st.vregs p.rNum) (ic.st.vregs p.rDen)),
                  by simp [MonoEnv.bind, hq1], ?_⟩
                rw [hpv]
                exact hout
              · simp only [hq1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true] at hpv
                obtain ⟨v, hev, hmatch⟩ := hvm q hpv.1
                refine ⟨v, by simpa [MonoEnv.bind, hq1] using hev, ?_⟩
                exact hw.matches (fun r hr => avoidsB_sound _ _ (hpv.2 r hr)) hmatch
            · exact hw.jp hprot (jp_subset hjps hj')
    · contradiction
  · contradiction

/-! ## What is accepted and what is refused -/

/-- The checker on one division `v1 / v2` (or `v1 % v2`) of `fn` in the blocks `bs`, with the facts `fs`. -/
private def on (fs : List RegFact) (fn : Lean.Name) (bs : Array Block) : Bool :=
  check fs (arithCtx fn (diamondTarget bs)) (arithNode fn)

private def u8Div : Lean.Name := wn "UInt8" "div"
private def u8Mod : Lean.Name := wn "UInt8" "mod"
private def u32Div : Lean.Name := wn "UInt32" "div"
private def u32Mod : Lean.Name := wn "UInt32" "mod"

private def bytes : List RegFact := [.masked 1 0xFF, .masked 2 0xFF]

/-- Two registers known to be bytes need no mask. -/
theorem u8_ok : on bytes u8Div #[guardBlk, divZeroBlk, nzBlk .div64, joinBlk] = true ∧
    on bytes u8Mod #[guardBlk, modZeroBlk, nzBlk .mod64, joinBlk] = true := by decide

/-- Without the fact about either operand the same blocks are refused, and so with a fact that is too weak. -/
theorem u8_needs_facts :
    on [] u8Div #[guardBlk, divZeroBlk, nzBlk .div64, joinBlk] = false ∧
    on [.masked 1 0xFF] u8Div #[guardBlk, divZeroBlk, nzBlk .div64, joinBlk] = false ∧
    on [.masked 2 0xFF] u8Div #[guardBlk, divZeroBlk, nzBlk .div64, joinBlk] = false ∧
    on [.masked 1 0xFFFF, .masked 2 0xFF] u8Div #[guardBlk, divZeroBlk, nzBlk .div64, joinBlk] = false := by
  decide

/-- `a % 0` must be `a`, not zero; and `a / 0` must be zero. -/
theorem u8_zero_result :
    on bytes u8Mod #[guardBlk, divZeroBlk, nzBlk .mod64, joinBlk] = false ∧
    on bytes u8Div #[guardBlk, modZeroBlk, nzBlk .div64, joinBlk] = false := by decide

/-- The entry block that cuts the divisor to 32 bits and tests the cut value. -/
private def cutBlk : Block :=
  { id := 0, stmts := #[.constImm 9 0xFFFFFFFF, .binOp .and64 12 2 9], term := .brCmpImm .ne 12 0 2 #[] 1 #[] }

private def nz32 (op : BinOp) (den : VReg) : Block :=
  { id := 2, stmts := #[.binOp op 4 1 den], term := .jmp 3 #[4] }

/-- The zero block of a 32-bit remainder: the low half of the numerator. -/
private def cutNumBlk : Block :=
  { id := 1, stmts := #[.constImm 5 0xFFFFFFFF, .binOp .and64 7 1 5], term := .jmp 3 #[7] }

/-- The 32-bit instructions cut their numerator themselves, so this shape needs no fact. -/
theorem u32_ok : on [] u32Div #[cutBlk, divZeroBlk, nz32 .div32 12, joinBlk] = true ∧
    on [] u32Mod #[cutBlk, cutNumBlk, nz32 .mod32 12, joinBlk] = true := by decide

/-- Testing the whole register does not protect `div32`, which traps on the divisor `2 ^ 32`. -/
theorem u32_guard_on_whole_word_rejected :
    on [] u32Div #[guardBlk, divZeroBlk, nz32 .div32 2, joinBlk] = false := by decide

/-- The remainder by zero is the cut numerator, and `div64` needs a numerator that is cut. -/
theorem u32_uncut_numerator_rejected :
    on [] u32Mod #[cutBlk, modZeroBlk, nz32 .mod32 12, joinBlk] = false ∧
    on [] u32Div #[cutBlk, divZeroBlk, nz32 .div64 12, joinBlk] = false := by decide

/-- The 32-bit instruction is not a division of two bytes or of two words. -/
theorem div32_other_widths_rejected :
    on [] u8Div #[cutBlk, divZeroBlk, nz32 .div32 12, joinBlk] = false ∧
    on [] u64Div #[cutBlk, divZeroBlk, nz32 .div32 12, joinBlk] = false := by decide

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.LowerABIEndToEnd.NarrowDiv."

end LeanSVM.Compiler.LowerABIEndToEnd.NarrowDiv

#print axioms LeanSVM.Compiler.LowerABIEndToEnd.NarrowDiv.check_step

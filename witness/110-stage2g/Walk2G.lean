import LeanSVM.Compiler.StrictElfDischarge
import LeanSVM.Compiler.StrictElfDischargeCursor
import Lean
open Lean Elab Term in
/-- reference a `private` constant of module `LeanSVM.Compiler.SpillReachability` -/
elab "pconst% " n:ident : term => do
  let nm := (Name.mkNum (`_private ++ `LeanSVM.Compiler.SpillReachability) 0) ++ `LeanSVM.Compiler.SpillReachability ++ n.getId
  let env ← getEnv
  unless env.contains nm do throwError "no such private const {nm}"
  return mkConst nm
/-! lean-svm `bb9bfe3` (Stage 2G). Toly's 2G walk domain is computed only for the entry function:
    `computeWalkCleanBlocks` returns `[]` when `u != 0` (SpillReachability.lean:211), so with
    `useAccWalk = true` every helper block starts `accClean = false` and may not hold a walk value
    (`checkSpillBlockWith`, :230). In all 12 compiled Percolator programs the account walk lives in a
    helper (EvilMatcher `fn_0_`; the other 11 `fn_1_` → `fn_2_`). Below: the verbatim EvilMatcher loop in a
    reachable helper fails `checkSpillProgFrame` for EVERY certificate (either `useAccWalk`), so no
    `FullReplayCertificate` / `FullCursorReplayCertificate` exists; the same loop in the entry IS accepted. -/
set_option autoImplicit false
namespace Walk2G
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler.Proofs LeanSVM.Compiler LeanSVM.Compiler.SpillTransfer LeanSVM.Compiler.SpillReachability
open LeanSVM.Compiler.RuntimeFrameSafety LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.StrictElfDischarge LeanSVM.Compiler.StrictElfDischargeCursor

abbrev AccessFn := Nat → Int → Int → Nat → SpillEnv → List (Int × Int) → Stmt → Bool
abbrev St := SpillEnv × List (Int × Int) × Bool
abbrev runP := pconst% runSpillStmtsWith
abbrev stepP := pconst% stepSpillStmtWith
abbrev termT := pconst% termTargets

theorem runP_nil (acc : AccessFn) (cert : SpillProgCert) (u : Nat) (lo hi : Int) (sa : Nat) (st : St) :
    runP acc cert u lo hi sa st [] = some st := rfl
theorem runP_cons (acc : AccessFn) (cert : SpillProgCert) (u : Nat) (lo hi : Int) (sa : Nat) (st : St)
    (s : Stmt) (rest : List Stmt) :
    runP acc cert u lo hi sa st (s :: rest) = (stepP acc cert u lo hi sa st s).bind (runP acc cert u lo hi sa · rest) := rfl

/-- verbatim copies of the private checker defs (tied to `checkSpillProgFrame` by `rfl` below) -/
def cleanW (acc : AccessFn) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
    (fc : SpillFuncCert) (f : Func) : List BlockId :=
  if !cert.useAccWalk || u != 0 then []
  else
    let allIds := f.blocks.toList.map (·.id)
    (List.range f.blocks.size).foldl (fun clean _ =>
      f.blocks.toList.foldl (fun cur b =>
        let ok := if b.id ∈ cur then
            match lookupKey fc.blocks b.id with
            | some e =>
              match runP acc cert u spLo spHi f.stackAllocBytes
                  (e, blockWritten fc b.id, true) b.stmts.toList with
              | some (_, _, true) => true
              | _ => false
            | none => false
          else false
        if ok then cur else cur.filter (fun id => !(id ∈ termT b.term))) clean) allIds
def blockW (acc : AccessFn) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
    (cleanSet : List BlockId) (fc : SpillFuncCert) (stackAllocBytes : Nat) (blocks : Array Block)
    (b : Block) : Bool :=
  let initClean := !cert.useAccWalk || b.id ∈ cleanSet
  match lookupKey fc.blocks b.id with
  | none => false
  | some e => (initClean || !e.hasWalk) &&
      match runP acc cert u spLo spHi stackAllocBytes
          (e, blockWritten fc b.id, initClean) b.stmts.toList with
      | none => false
      | some exitSt => checkSpillTerm cleanSet fc blocks exitSt b.term cert.useAccWalk
def funcW (acc : AccessFn) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
    (fc : SpillFuncCert) (f : Func) : Bool :=
  let cleanSet := cleanW acc cert u spLo spHi fc f
  decide (fc.summary.calleeParams = f.params) &&
  writtenLe fc.summary.calleeInit (blockWritten fc 0) &&
  fc.summary.calleeWrites.all (fun iv => decide (iv.2 ≤ -4096)) &&
  (!cert.useAccWalk || u != 0 || 0 ∈ cleanSet) &&
  (match lookupKey fc.blocks 0 with | some e => fc.summary.calleeEntry.le e | none => false) &&
  f.blocks.toList.all (blockW acc cert u spLo spHi cleanSet fc f.stackAllocBytes f.blocks)
def progW (acc : AccessFn) (maxDepth : Nat) (initStackSp : Int)
    (cert : SpillProgCert) (p : Program) : Bool :=
  let (eLo, eHi) := nodeSpBounds initStackSp (depthsOfNode p maxDepth 0)
  decide (cert.frameLo ≤ 0x300000000) &&
  cert.entry.summary.calleeInit.isEmpty &&
  funcW acc cert 0 eLo eHi cert.entry p.entry &&
  (List.range p.helpers.size).all fun i =>
    match p.helpers[i]? with
    | none => false
    | some hf =>
      let ds := depthsOfNode p maxDepth (i + 1)
      if ds.isEmpty then true
      else match lookupKey cert.helpers hf.labelPrefix with
        | some hfc =>
          let (hLo, hHi) := nodeSpBounds initStackSp ds
          funcW acc cert (i + 1) hLo hHi hfc hf
        | none => false

theorem checkSpillProgFrame_eq (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (initStackSp : Int) (cert : SpillProgCert) (p : Program) :
    checkSpillProgFrame fcert ec hs initStackSp cert p =
      progW (fun u lo hi sa e w s =>
        checkSpillAccessFrame lo hi cert.frameLo sa p.rodata.size
          (ancSpillIntervals p fcert ec hs u) (allReachSpillIntervalsFor p fcert ec hs u) e w s)
        fcert.maxDepth initStackSp cert p := rfl

theorem cleanW_helper {acc : AccessFn} {cert : SpillProgCert} {u : Nat} {lo hi : Int} {fc : SpillFuncCert}
    {f : Func} (hu : u ≠ 0) : cleanW acc cert u lo hi fc f = [] := by
  unfold cleanW
  have : (u != 0) = true := by simpa using hu
  simp [this]
/-! ### the `parseIxOnly` account-walk loop (compiled blocks bb0,1,3,5,6,7,8,10 of EvilMatcher fn_0_) -/

/-- Exact `parseIxOnly` account-skipping loop extracted verbatim from `Percolator.EvilMatcher.handleEvil`
    (`bb0, bb1, bb3, bb5, bb6, bb7, bb8, bb10` — shared by all 12/12 Percolator ELFs). -/
def parseIxLoopFunc : Func :=
  { name := "parseIxOnly", labelPrefix := "parseIxOnly", isEntry := true, params := #[0],
    stackAllocBytes := 0, nextVReg := 32,
    blocks := #[
      { id := 0, params := #[],
        stmts := #[.load .b8 2 0 0, .binImm .add64 4 0 8],
        term := .jmp 1 #[4, 2] },
      { id := 1, params := #[5, 6],
        stmts := #[],
        term := .brCmpImm .ne 6 0 3 #[] 10 #[] },
      { id := 3, params := #[],
        stmts := #[.load .b1 13 5 0],
        term := .brCmpImm .ne 13 255 6 #[] 7 #[] },
      { id := 5, params := #[12],
        stmts := #[],
        term := .jmp 8 #[] },
      { id := 6, params := #[],
        stmts := #[.binImm .add64 17 5 8],
        term := .jmp 5 #[17] },
      { id := 7, params := #[],
        stmts := #[.load .b8 21 5 80, .binImm .add64 23 21 10343,
                   .binImm .and64 25 23 (-8), .binOp .add64 26 5 25],
        term := .jmp 5 #[26] },
      { id := 8, params := #[],
        stmts := #[.binImm .add64 29 6 (-1)],
        term := .jmp 1 #[12, 29] },
      { id := 10, params := #[],
        stmts := #[.load .b8 31 5 0],
        term := .ret 31 }
    ] }

def parseIxLoopProg : Program :=
  { entry := parseIxLoopFunc, helpers := #[], rodata := .empty }


theorem add64_unknown_right (a : SpillVal) : spillBinTransfer .add64 a .unknown = .unknown := by
  cases a <;> (try rfl) <;> (first
    | (rename_i x y z; cases x <;> cases y <;> cases z <;> rfl)
    | (rename_i x y; cases x <;> cases y <;> rfl)
    | (rename_i x; cases x <;> rfl))
theorem binT_unknown_const (op : BinOp) (c : UInt64) (h : op = .add64 ∨ op = .and64) :
    spillBinTransfer op .unknown (.const c) = .unknown := by
  rcases h with rfl | rfl <;> rfl
theorem hAccT (sa : Nat) (sz : SBPF.MemSize) (d r : VReg) (o : Int16) (lo hi frameLo : Int) (n : Nat) (anc all : List (Int × Int))
    (e : SpillEnv) (w : List (Int × Int)) (hU : e.get r = .unknown) :
    checkSpillAccessFrame lo hi frameLo sa n anc all e w (.load sz d r o) = false := by
  simp [checkSpillAccessFrame, spillAccessOkFrameRel, spillAccessOkNonWalk, spillShiftAddrRange, hU, spillAddr]
  cases sz <;> decide

theorem spillVal_le_unknown_eq {b : SpillVal} (h : SpillVal.le .unknown b = true) :
    b = .unknown := by
  unfold SpillVal.le at h
  split at h
  · rename_i hT
    simp only [Bool.or_eq_true, beq_iff_eq] at hT
    rcases hT with (h1 | h2) | h3
    · cases h1
    · exact h2
    · exact h3.symm
  · cases b <;> simp [spillAddr] at h

theorem spillEnv_get_of_le_unknown {a b : SpillEnv} {r : VReg}
    (hLe : a.le b = true) (hUnk : a.get r = .unknown) : b.get r = .unknown := by
  by_cases hMem : ∃ v, (r, v) ∈ b.entries
  · rcases hMem with ⟨v, hv⟩
    have h1 := List.all_eq_true.mp hLe (r, v) hv
    rw [hUnk] at h1
    exact spillVal_le_unknown_eq h1
  · unfold SpillEnv.get
    clear hLe hUnk
    cases b with
    | mk entries =>
      dsimp only at hMem ⊢
      induction entries with
      | nil => rfl
      | cons kv rest ih =>
        rcases kv with ⟨k, v⟩
        have hne : k ≠ r := fun hEq => hMem ⟨v, hEq ▸ List.mem_cons_self⟩
        simp only [SpillEnv.getList, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact ih fun ⟨v', hv'⟩ => hMem ⟨v', List.mem_cons_of_mem _ hv'⟩



/-- the five loop blocks (bb1, bb5, bb7, bb8, bb10) -/
def LB1 : Block := parseIxLoopFunc.blocks[1]
def LB5 : Block := parseIxLoopFunc.blocks[3]
def LB7 : Block := parseIxLoopFunc.blocks[5]
def LB8 : Block := parseIxLoopFunc.blocks[6]
/-- `f` contains the account-walk loop blocks verbatim (and resolves their labels to them). -/
structure HasLoop (f : Func) : Prop where
  m1 : LB1 ∈ f.blocks.toList
  m5 : LB5 ∈ f.blocks.toList
  m7 : LB7 ∈ f.blocks.toList
  m8 : LB8 ∈ f.blocks.toList
  ex10 : ∃ b10 : Block, b10 ∈ f.blocks.toList ∧ b10.id = 10 ∧ b10.params = #[] ∧
    (∃ rest, b10.stmts.toList = Stmt.load .b8 31 5 0 :: rest) ∧ findBlock? f.blocks.toList 10 = some b10
  f1 : findBlock? f.blocks.toList 1 = some LB1
  f5 : findBlock? f.blocks.toList 5 = some LB5
  f8 : findBlock? f.blocks.toList 8 = some LB8

theorem HasLoop_parseIxLoopFunc : HasLoop parseIxLoopFunc :=
  ⟨by simp [LB1, parseIxLoopFunc], by simp [LB5, parseIxLoopFunc], by simp [LB7, parseIxLoopFunc],
   by simp [LB8, parseIxLoopFunc], ⟨parseIxLoopFunc.blocks[7], by simp [parseIxLoopFunc], rfl, rfl, ⟨[], rfl⟩, rfl⟩,
   rfl, rfl, rfl⟩

/-- computable test used to scan the real compiled ELFs -/
def HasLoopB (f : Func) : Bool :=
  decide (LB1 ∈ f.blocks.toList) && decide (LB5 ∈ f.blocks.toList) && decide (LB7 ∈ f.blocks.toList) &&
  decide (LB8 ∈ f.blocks.toList) &&
  decide (findBlock? f.blocks.toList 1 = some LB1) && decide (findBlock? f.blocks.toList 5 = some LB5) &&
  decide (findBlock? f.blocks.toList 8 = some LB8) &&
  (match findBlock? f.blocks.toList 10 with
   | some b => decide (b.id = 10) && decide (b.params = #[]) &&
       (match b.stmts.toList with | Stmt.load .b8 31 5 0 :: _ => true | _ => false)
   | none => false)

theorem HasLoop_of_B {f : Func} (h : HasLoopB f = true) : HasLoop f := by
  unfold HasLoopB at h
  cases hf : findBlock? f.blocks.toList 10 with
  | none => simp [hf] at h
  | some b =>
    simp only [hf, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨m1, m5⟩, m7⟩, m8⟩, f1⟩, f5⟩, f8⟩, ⟨hid, hpar⟩, hst⟩ := h
    have hmem : b ∈ f.blocks.toList := by
      have := List.mem_of_find?_eq_some hf
      simpa [findBlock?] using this
    refine ⟨m1, m5, m7, m8, ⟨b, hmem, hid, hpar, ?_, hf⟩, f1, f5, f8⟩
    generalize hl : b.stmts.toList = l at hst ⊢
    match l, hst with
    | Stmt.load .b8 31 5 0 :: tail, _ => exact ⟨tail, rfl⟩

theorem progW_entry (acc : AccessFn) (md : Nat) (i : Int) (cert : SpillProgCert) (p : Program)
    (h : progW acc md i cert p = true) :
    ∃ lo hi, funcW acc cert 0 lo hi cert.entry p.entry = true := by
  unfold progW at h
  generalize nodeSpBounds i (depthsOfNode p md 0) = b at h
  obtain ⟨lo, hi⟩ := b
  simp only [Bool.and_eq_true] at h
  exact ⟨lo, hi, h.1.2⟩

theorem progW_helper (acc : AccessFn) (md : Nat) (i : Int) (cert : SpillProgCert) (p : Program)
    (h : progW acc md i cert p = true) (j : Nat) (hf : Func) (hj : p.helpers[j]? = some hf)
    (hd : (depthsOfNode p md (j + 1)).isEmpty = false) :
    ∃ hfc lo hi, funcW acc cert (j + 1) lo hi hfc hf = true := by
  unfold progW at h
  generalize nodeSpBounds i (depthsOfNode p md 0) = b at h
  obtain ⟨lo0, hi0⟩ := b
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hr : j ∈ List.range p.helpers.size := by
    have hlt : j < p.helpers.size := ((Array.getElem?_eq_some_iff).1 hj).1
    simpa using hlt
  have hh := h.2 j hr
  simp only [hj, hd] at hh
  cases hl : lookupKey cert.helpers hf.labelPrefix with
  | none => simp [hl] at hh
  | some hfc =>
    simp only [hl] at hh
    generalize nodeSpBounds i (depthsOfNode p md (j + 1)) = b2 at hh
    obtain ⟨lo, hi⟩ := b2
    exact ⟨hfc, lo, hi, by simpa using hh⟩


/-! ### 2G-specific lemmas -/
theorem blockW_true {acc cert u lo hi cs fc sa bl b} (h : blockW acc cert u lo hi cs fc sa bl b = true) :
    ∃ e exit, lookupKey fc.blocks b.id = some e ∧
      runP acc cert u lo hi sa (e, blockWritten fc b.id, (!cert.useAccWalk || decide (b.id ∈ cs))) b.stmts.toList = some exit ∧
      checkSpillTerm cs fc bl exit b.term cert.useAccWalk = true := by
  unfold blockW at h
  cases hl : lookupKey fc.blocks b.id with
  | none => simp [hl] at h
  | some e =>
    simp only [hl, Bool.and_eq_true] at h
    obtain ⟨_, h⟩ := h
    split at h
    · cases h
    · rename_i exit hr
      exact ⟨e, exit, rfl, hr, h⟩

theorem edge_true {cs fc bl env w c tgt args uw} (h : checkEdgeTo cs fc bl env w c tgt args uw = true) :
    ∃ tb tgtEnv, findBlock? bl.toList tgt = some tb ∧ lookupKey fc.blocks tgt = some tgtEnv ∧
      checkSpillEdge env tgtEnv tb.params args uw = true := by
  unfold checkEdgeTo at h
  cases h1 : findBlock? bl.toList tgt with
  | none => simp [h1] at h
  | some tb =>
    cases h2 : lookupKey fc.blocks tgt with
    | none => simp [h1, h2] at h
    | some te =>
      simp only [h1, h2, Bool.and_eq_true] at h
      exact ⟨tb, te, rfl, rfl, h.1.2⟩

theorem getList_mem {xs : List (VReg × SpillVal)} {r : VReg} (h : SpillEnv.getList xs r ≠ .unknown) :
    ∃ v, (r, v) ∈ xs := by
  induction xs with
  | nil => exact absurd rfl h
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [SpillEnv.getList] at h
    by_cases hk : k = r
    · subst hk; exact ⟨v, List.mem_cons_self⟩
    · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨v', hv'⟩ := ih h
      exact ⟨v', List.mem_cons_of_mem _ hv'⟩

/-- an `.unknown` source value stays `.unknown` across any accepted edge, including the walk edges -/
theorem edge_unknown {src dst : SpillEnv} {params args : Array VReg} {uw : Bool} {r : VReg}
    (h : checkSpillEdge src dst params args uw = true)
    (hU : (bindSpillParams src params args).get r = .unknown) : dst.get r = .unknown := by
  unfold checkSpillEdge at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with hLe | ⟨_, hW⟩
  · exact spillEnv_get_of_le_unknown hLe hU
  · by_cases hne0 : dst.get r = .unknown
    · exact hne0
    exfalso
    have hne := hne0
    obtain ⟨v, hv⟩ := getList_mem (xs := dst.entries) (r := r) hne
    have hne' : dst.get r ≠ .unknown := hne
    rcases hW with h0 | h1
    · unfold checkWalkEdge0 at h0
      simp only [Bool.and_eq_true] at h0
      have hp := List.all_eq_true.mp h0.2 (r, v) hv
      simp only at hp
      revert hp hne'
      generalize dst.get r = tv
      intro hne' hp
      split at hp
      all_goals simp_all
      rename_i tv' _ _ _
      exact hne' (spillVal_le_unknown_eq hp.2)
    · unfold checkWalkEdgeSucc at h1
      simp only [Bool.and_eq_true] at h1
      have hp := List.all_eq_true.mp h1.2 (r, v) hv
      simp only at hp
      revert hp hne'
      generalize dst.get r = tv
      intro hne' hp
      split at hp
      all_goals simp_all
      exact hne' (spillVal_le_unknown_eq hp.2)

def plainB : Stmt → Bool
  | .call .. => false | .syscall .. => false | .store .. => false | .storeImm .. => false | _ => true

theorem stepP_plain_env {acc : AccessFn} {cert : SpillProgCert} {u : Nat} {lo hi : Int} {sa : Nat}
    {st : St} {s : Stmt} (hp : plainB s = true) {r : St} (h : stepP acc cert u lo hi sa st s = some r) :
    r.1 = spillStmtEnvRange lo hi cert.frameLo sa st.1 s cert.useAccWalk st.2.2 ∧ r.2.2 = st.2.2 := by
  cases s
  all_goals simp only [plainB] at hp
  all_goals try cases hp
  all_goals
    change (if _ then some _ else none) = some r at h
    split at h
    · cases h; exact ⟨rfl, rfl⟩
    · cases h

theorem runP_env {acc : AccessFn} {cert : SpillProgCert} {u : Nat} {lo hi : Int} {sa : Nat} :
    ∀ (l : List Stmt) (st r : St), (∀ s ∈ l, plainB s = true) →
      runP acc cert u lo hi sa st l = some r →
      r.1 = l.foldl (fun e s => spillStmtEnvRange lo hi cert.frameLo sa e s cert.useAccWalk st.2.2) st.1 ∧
      r.2.2 = st.2.2
  | [], st, r, _, h => by rw [runP_nil] at h; cases h; exact ⟨rfl, rfl⟩
  | s :: rest, st, r, hp, h => by
    rw [runP_cons] at h
    cases hs : stepP acc cert u lo hi sa st s with
    | none => simp [hs] at h
    | some st' =>
      simp only [hs, Option.bind_some] at h
      obtain ⟨h1, h2⟩ := stepP_plain_env (hp s (by simp)) hs
      obtain ⟨ih1, ih2⟩ := runP_env rest st' r (fun s' hs' => hp s' (by simp [hs'])) h
      refine ⟨?_, ih2.trans h2⟩
      rw [ih1, h2, h1]; rfl

theorem mapVals_get_unknown {e : SpillEnv} {f : SpillVal → SpillVal} {r : VReg}
    (hf : f .unknown = .unknown) (he : e.get r = .unknown) : (e.mapVals f).get r = .unknown := by
  unfold SpillEnv.mapVals SpillEnv.get at *
  generalize e.entries = xs at he
  induction xs with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [List.map_cons, SpillEnv.getList] at he ⊢
    by_cases hk : k = r
    · simp only [hk, beq_self_eq_true, ↓reduceIte] at he ⊢; rw [he, hf]
    · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte] at he ⊢; exact ih he

theorem refine1_unknown (e : SpillEnv) (uw : Bool) (he : e.get 5 = .unknown) :
    (spillRefineBranch e LB1.term false uw).get 5 = .unknown := by
  have hB : (spillRefineVar e CmpOp.ne.invert 6 (.const (signExt32 0))).get 5 = .unknown := by
    simpa [spillRefineVar, SpillEnv.get, SpillEnv.set, SpillEnv.getList] using he
  have hRB : spillRefineBranch e LB1.term false uw =
      (if uw then spillRefineWalkBranch (spillRefineVar e CmpOp.ne.invert 6 (.const (signExt32 0))) LB1.term false
       else spillRefineVar e CmpOp.ne.invert 6 (.const (signExt32 0))) := rfl
  rw [hRB]
  cases uw
  · exact hB
  · simp only [↓reduceIte]
    generalize spillRefineVar e CmpOp.ne.invert 6 (.const (signExt32 0)) = e' at hB
    change (spillRefineWalkBranch e' (.brCmpImm .ne 6 0 3 #[] 10 #[]) false).get 5 = .unknown
    unfold spillRefineWalkBranch
    dsimp only
    repeat' split
    all_goals first | exact hB | exact mapVals_get_unknown rfl hB

theorem runP_load_unknown2 {acc : AccessFn} {cert : SpillProgCert} {u : Nat} {lo hi : Int} {sa : Nat}
    (hAcc : ∀ u lo hi sa e w sz d r o, e.get r = .unknown → acc u lo hi sa e w (.load sz d r o) = false)
    (st : St) (sz d r o) (rest : List Stmt) (hU : st.1.get r = .unknown) {x} :
    runP acc cert u lo hi sa st (.load sz d r o :: rest) = some x → False := by
  intro h
  rw [runP_cons] at h
  have hs : stepP acc cert u lo hi sa st (.load sz d r o) = none := by
    change (if _ && acc u lo hi sa st.1 st.2.1 (.load sz d r o) then some _ else none) = none
    rw [hAcc _ _ _ _ _ _ _ _ _ _ hU]
    simp
  rw [hs] at h
  cases h

/-- bb7 with `useWalk && accClean = false`: the stride sum `v26` is `.unknown` -/
theorem bb7_unknown (lo hi fl : Int) (sa : Nat) (e : SpillEnv) (W C : Bool) (hWC : (W && C) = false) :
    (LB7.stmts.toList.foldl (fun e s => spillStmtEnvRange lo hi fl sa e s W C) e).get 26 = .unknown := by
  cases W <;> cases C <;> simp at hWC <;>
  simp [LB7, parseIxLoopFunc, List.foldl, spillStmtEnvRange, SpillEnv.get, SpillEnv.set, SpillEnv.getList,
    binT_unknown_const, add64_unknown_right]

theorem bb8_get12 (lo hi fl : Int) (sa : Nat) (e : SpillEnv) (W C : Bool) :
    (LB8.stmts.toList.foldl (fun e s => spillStmtEnvRange lo hi fl sa e s W C) e).get 12 = e.get 12 := by
  simp [LB8, parseIxLoopFunc, List.foldl, spillStmtEnvRange, SpillEnv.get, SpillEnv.set, SpillEnv.getList]

/-- Main lemma: the verbatim compiled loop is rejected in any function when `useAccWalk = false`,
    and in any HELPER (`u ≠ 0`) for every certificate, including `useAccWalk = true`. -/
theorem stride_funcW_false (acc : AccessFn)
    (hAcc : ∀ u lo hi sa e w sz d r o, e.get r = .unknown → acc u lo hi sa e w (.load sz d r o) = false)
    (cert : SpillProgCert) (u : Nat) (lo hi : Int) (fc : SpillFuncCert) (f : Func) (hL : HasLoop f)
    (hNW : cert.useAccWalk = false ∨ u ≠ 0) :
    funcW acc cert u lo hi fc f = false := by
  cases hT : funcW acc cert u lo hi fc f with
  | false => rfl
  | true =>
  exfalso
  generalize hcs : cleanW acc cert u lo hi fc f = cs
  have hAll : ∀ b ∈ f.blocks.toList,
      blockW acc cert u lo hi cs fc f.stackAllocBytes f.blocks b = true := by
    unfold funcW at hT
    simp only [Bool.and_eq_true, List.all_eq_true] at hT
    rw [← hcs]; exact hT.2
  have hWC : ∀ id : BlockId, (cert.useAccWalk && (!cert.useAccWalk || decide (id ∈ cs))) = false := by
    intro id
    rcases hNW with hW | hu
    · simp [hW]
    · rw [← hcs, cleanW_helper hu]; cases cert.useAccWalk <;> simp
  -- bb7
  obtain ⟨e7, x7, k7, r7, t7⟩ := blockW_true (hAll LB7 hL.m7)
  obtain ⟨hx7, _⟩ := runP_env _ _ _ (by decide) r7
  have hv26 : x7.1.get 26 = .unknown := by rw [hx7]; exact bb7_unknown _ _ _ _ _ _ _ (hWC _)
  have t7' : checkEdgeTo cs fc f.blocks x7.1 x7.2.1 x7.2.2 5 #[26] cert.useAccWalk = true := t7
  obtain ⟨tb5, e5, f5, k5e, ed5⟩ := edge_true t7'
  rw [hL.f5] at f5; cases f5
  have e5_12 : e5.get 12 = .unknown := edge_unknown ed5
    (by simpa [LB5, parseIxLoopFunc, bindSpillParams, SpillEnv.get, SpillEnv.set, SpillEnv.getList] using hv26)
  -- bb5
  obtain ⟨e5b, x5, k5, r5, t5⟩ := blockW_true (hAll LB5 hL.m5)
  have hE5 : e5b = e5 := Option.some.inj ((show lookupKey fc.blocks 5 = some e5b from k5).symm.trans k5e)
  subst hE5
  change runP _ _ _ _ _ _ _ [] = some x5 at r5
  rw [runP_nil] at r5
  cases r5
  have t5' : checkEdgeTo cs fc f.blocks e5b (blockWritten fc LB5.id) _ 8 #[] cert.useAccWalk = true := t5
  obtain ⟨tb8, e8, f8, k8e, ed8⟩ := edge_true t5'
  rw [hL.f8] at f8; cases f8
  have e8_12 : e8.get 12 = .unknown := edge_unknown ed8
    (by simpa [LB8, parseIxLoopFunc, bindSpillParams] using e5_12)
  -- bb8
  obtain ⟨e8b, x8, k8, r8, t8⟩ := blockW_true (hAll LB8 hL.m8)
  have hE8 : e8b = e8 := Option.some.inj ((show lookupKey fc.blocks 8 = some e8b from k8).symm.trans k8e)
  subst hE8
  obtain ⟨hx8, _⟩ := runP_env _ _ _ (by decide) r8
  have hx8_12 : x8.1.get 12 = .unknown := by rw [hx8, bb8_get12]; exact e8_12
  have t8' : checkEdgeTo cs fc f.blocks x8.1 x8.2.1 x8.2.2 1 #[12, 29] cert.useAccWalk = true := t8
  obtain ⟨tb1, e1, f1, k1e, ed1⟩ := edge_true t8'
  rw [hL.f1] at f1; cases f1
  have e1_5 : e1.get 5 = .unknown := edge_unknown ed1
    (by simpa [LB1, parseIxLoopFunc, bindSpillParams, SpillEnv.get, SpillEnv.set, SpillEnv.getList] using hx8_12)
  -- bb1
  obtain ⟨e1b, x1, k1, r1, t1⟩ := blockW_true (hAll LB1 hL.m1)
  have hE1 : e1b = e1 := Option.some.inj ((show lookupKey fc.blocks 1 = some e1b from k1).symm.trans k1e)
  subst hE1
  change runP _ _ _ _ _ _ _ [] = some x1 at r1
  rw [runP_nil] at r1
  cases r1
  have t1' : (checkEdgeTo cs fc f.blocks (spillRefineBranch e1b LB1.term true cert.useAccWalk)
        (blockWritten fc LB1.id) _ 3 #[] cert.useAccWalk &&
      checkEdgeTo cs fc f.blocks (spillRefineBranch e1b LB1.term false cert.useAccWalk)
        (blockWritten fc LB1.id) _ 10 #[] cert.useAccWalk) = true := t1
  rw [Bool.and_eq_true] at t1'
  obtain ⟨tb10, e10, f10, k10e, ed10⟩ := edge_true t1'.2
  obtain ⟨b10, m10, id10, par10, ⟨rest, hrest⟩, f10'⟩ := hL.ex10
  rw [f10'] at f10
  have hb10 : tb10 = b10 := (Option.some.inj f10).symm
  subst hb10
  have e10_5 : e10.get 5 = .unknown := edge_unknown ed10
    (by simpa [par10, bindSpillParams] using refine1_unknown e1b cert.useAccWalk e1_5)
  -- bb10: load [v5 + 0] through an `.unknown` pointer is rejected
  obtain ⟨e10b, x10, k10, r10, _⟩ := blockW_true (hAll tb10 m10)
  have hE10 : e10b = e10 := Option.some.inj ((id10 ▸ k10 : lookupKey fc.blocks 10 = some e10b).symm.trans k10e)
  subst hE10
  rw [hrest] at r10
  exact runP_load_unknown2 hAcc _ .b8 31 5 0 rest e10_5 r10

/-- Program level: a reachable helper containing the verbatim compiled loop fails `checkSpillProgFrame`
    for EVERY spill certificate (both `useAccWalk` values); in the entry it fails for `useAccWalk = false`. -/
theorem checkSpillProgFrame_false_of_helper_loop (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (initSp : Int) (cert : SpillProgCert) (p : Program)
    (hL : (HasLoop p.entry ∧ cert.useAccWalk = false) ∨ ∃ j hf, p.helpers[j]? = some hf ∧ HasLoop hf ∧
      (depthsOfNode p fcert.maxDepth (j + 1)).isEmpty = false) :
    checkSpillProgFrame fcert ec hs initSp cert p = false := by
  rw [checkSpillProgFrame_eq]
  have hAcc : ∀ u lo hi sa e w sz d r o, e.get r = .unknown →
      (fun u lo hi sa e w s =>
        checkSpillAccessFrame lo hi cert.frameLo sa p.rodata.size
          (ancSpillIntervals p fcert ec hs u) (allReachSpillIntervalsFor p fcert ec hs u) e w s)
        u lo hi sa e w (.load sz d r o) = false := fun u lo hi sa e w sz d r o hU =>
    hAccT sa sz d r o lo hi cert.frameLo _ _ _ e w hU
  cases hT : progW (fun u lo hi sa e w s =>
        checkSpillAccessFrame lo hi cert.frameLo sa p.rodata.size
          (ancSpillIntervals p fcert ec hs u) (allReachSpillIntervalsFor p fcert ec hs u) e w s)
        fcert.maxDepth initSp cert p with
  | false => rfl
  | true =>
    exfalso
    rcases hL with ⟨hE, hNW⟩ | ⟨j, hf, hj, hLoop, hd⟩
    · obtain ⟨lo, hi, h⟩ := progW_entry _ _ _ _ _ hT
      rw [stride_funcW_false _ hAcc cert 0 lo hi cert.entry p.entry hE (Or.inl hNW)] at h
      cases h
    · obtain ⟨hfc, lo, hi, h⟩ := progW_helper _ _ _ _ _ hT j hf hj hd
      rw [stride_funcW_false _ hAcc cert (j + 1) lo hi hfc hf hLoop (Or.inr (Nat.succ_ne_zero j))] at h
      cases h

/-- Lift: if, for every frame certificate that passes `checkFrameLayout`, the loop helper is reachable,
    no `FullReplayCertificate` / `FullCursorReplayCertificate` exists for `p`. -/
theorem noFullCertificate_of_helper_loop (p : Program) (j : Nat) (hf : Func) (hj : p.helpers[j]? = some hf)
    (hLoop : HasLoop hf)
    (hReach : ∀ fcert : FrameLayoutCert, checkFrameLayout fcert p = true →
      (depthsOfNode p fcert.maxDepth (j + 1)).isEmpty = false) :
    (∀ c : FullCursorReplayCertificate, c.optReplay.optProg ≠ p) ∧
    (∀ c : FullReplayCertificate, c.optReplay.optProg ≠ p) := by
  refine ⟨fun c hEq => ?_, fun c hEq => ?_⟩
  · have hT := c.hSpillProgFrame
    have hF := c.hFrameLayout
    rw [hEq] at hT hF
    rw [checkSpillProgFrame_false_of_helper_loop _ _ _ _ _ p
      (Or.inr ⟨j, hf, hj, hLoop, hReach _ hF⟩)] at hT
    cases hT
  · have hT := c.hSpillProgFrame
    have hF := c.hFrameLayout
    rw [hEq] at hT hF
    rw [checkSpillProgFrame_false_of_helper_loop _ _ _ _ _ p
      (Or.inr ⟨j, hf, hj, hLoop, hReach _ hF⟩)] at hT
    cases hT

/-- Generic: with `useAccWalk = true`, an accepted certificate gives every block of every reachable helper
    a walk-free entry environment (the 2G walk domain is entry-only). -/
theorem helper_blocks_walkFree (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (initSp : Int) (cert : SpillProgCert) (p : Program)
    (hOk : checkSpillProgFrame fcert ec hs initSp cert p = true) (hW : cert.useAccWalk = true)
    (j : Nat) (hf : Func) (hj : p.helpers[j]? = some hf)
    (hd : (depthsOfNode p fcert.maxDepth (j + 1)).isEmpty = false) :
    ∃ hfc, lookupKey cert.helpers hf.labelPrefix = some hfc ∧
      ∀ b ∈ hf.blocks.toList, ∀ e, lookupKey hfc.blocks b.id = some e → e.hasWalk = false := by
  rw [checkSpillProgFrame_eq] at hOk
  unfold progW at hOk
  generalize nodeSpBounds initSp (depthsOfNode p fcert.maxDepth 0) = b0 at hOk
  obtain ⟨lo0, hi0⟩ := b0
  simp only [Bool.and_eq_true, List.all_eq_true] at hOk
  have hr : j ∈ List.range p.helpers.size := by
    have hlt : j < p.helpers.size := ((Array.getElem?_eq_some_iff).1 hj).1
    simpa using hlt
  have hh := hOk.2 j hr
  simp only [hj, hd] at hh
  cases hl : lookupKey cert.helpers hf.labelPrefix with
  | none => simp [hl] at hh
  | some hfc =>
    refine ⟨hfc, rfl, ?_⟩
    simp only [hl] at hh
    generalize nodeSpBounds initSp (depthsOfNode p fcert.maxDepth (j + 1)) = b2 at hh
    obtain ⟨lo, hi⟩ := b2
    have hF : funcW (fun u lo hi sa e w s => checkSpillAccessFrame lo hi cert.frameLo sa p.rodata.size
        (ancSpillIntervals p fcert ec hs u) (allReachSpillIntervalsFor p fcert ec hs u) e w s)
        cert (j + 1) lo hi hfc hf = true := by simpa using hh
    intro b hb e he
    unfold funcW at hF
    simp only [Bool.and_eq_true, List.all_eq_true] at hF
    have hB := hF.2 b hb
    rw [cleanW_helper (Nat.succ_ne_zero j)] at hB
    unfold blockW at hB
    simp only [he, hW, Bool.not_true, Bool.false_or, List.not_mem_nil, decide_false, Bool.and_eq_true,
      Bool.not_eq_true'] at hB
    exact hB.1

/-! ### Concrete instance: entry calls the verbatim loop as helper `parseIxOnly` (EvilMatcher shape:
    `entry` → `fn_0_`). No certificate of any kind exists. -/
def stubEntry : Func :=
  { name := "entry", labelPrefix := "entry", isEntry := true, params := #[0], stackAllocBytes := 0, nextVReg := 2,
    blocks := #[{ id := 0, params := #[], stmts := #[.call (some 1) "parseIxOnly" #[0]], term := .ret 1 }] }
def helperLoop : Func := { parseIxLoopFunc with isEntry := false }
def helperLoopProg : Program := { entry := stubEntry, helpers := #[helperLoop], rodata := .empty }

theorem helperLoopProg_reach (fcert : FrameLayoutCert) (h : checkFrameLayout fcert helperLoopProg = true) :
    (depthsOfNode helperLoopProg fcert.maxDepth 1).isEmpty = false := by
  have hmd : 1 ≤ fcert.maxDepth := by
    simp [checkFrameLayout, checkFuncLayout, checkStmtsCalls, helperLoopProg, stubEntry] at h
    have hR := h.1.2.1
    have hC := h.1.2.2
    revert hC
    cases lookupRank fcert.helperRanks "parseIxOnly" with
    | none => simp
    | some r => intro hC; simp at hC; omega
  have h1 : (1 : Nat) ∈ reachNodesAtDepth helperLoopProg 1 := by decide
  have hm : (1 : Nat) ∈ depthsOfNode helperLoopProg fcert.maxDepth 1 := by
    unfold depthsOfNode
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, h1⟩
  cases hD : depthsOfNode helperLoopProg fcert.maxDepth 1 with
  | nil => rw [hD] at hm; cases hm
  | cons _ _ => rfl

theorem helperLoopProg_no_fullCertificates :
    (∀ c : FullCursorReplayCertificate, c.optReplay.optProg ≠ helperLoopProg) ∧
    (∀ c : FullReplayCertificate, c.optReplay.optProg ≠ helperLoopProg) :=
  noFullCertificate_of_helper_loop helperLoopProg 0 helperLoop rfl
    (HasLoop_of_B (by decide)) helperLoopProg_reach

/-! ### Positive control: at `bb9bfe3` the SAME verbatim loop in the ENTRY, with the natural
    down-counting walk certificate, is accepted (2G closes our `add64 -1` point for entry loops). -/
def realLoopSpillCert : SpillProgCert :=
  { frameLo := 0x200000000, useAccWalk := true,
    entry :=
      ⟨[(0, ⟨[(0, .inputPtr 0 0)]⟩),
        (1, ⟨[(5, .accWalk false .any), (6, .accIdx true false false)]⟩),
        (3, ⟨[(5, .accWalk false .inBounds), (6, .accIdx true false true)]⟩),
        (6, ⟨[(5, .accWalk false .dup), (6, .accIdx true false true)]⟩),
        (7, ⟨[(5, .accWalk false .nonDup), (6, .accIdx true false true)]⟩),
        (5, ⟨[(12, .accWalk true .any), (6, .accIdx true false true)]⟩),
        (8, ⟨[(12, .accWalk true .any), (6, .accIdx true false true)]⟩),
        (10, ⟨[(5, .accWalk false .atEnd), (6, .accIdx true false false)]⟩)],
       ⟨#[0], ⟨[(0, .inputPtr 0 0)]⟩, .unknown, [], []⟩, []⟩,
    helpers := [] }
def realLoopFuncCert : FuncCert := (pconst% mkSpillFuncCert) parseIxLoopFunc 32 2
def realLoopFrameCert : FrameLayoutCert :=
  { maxDepth := 0, maxFrameBytes := 64, entryRank := 0, helperRanks := [] }
theorem realLoop_entry_walkCert_accepted_2G :
    checkSpillProgFrame realLoopFrameCert realLoopFuncCert [] ((STACK_MEM_LO + 4096).toNat : Int)
      realLoopSpillCert parseIxLoopProg = true := by
  decide +kernel

#print axioms stride_funcW_false
#print axioms checkSpillProgFrame_false_of_helper_loop
#print axioms noFullCertificate_of_helper_loop
#print axioms helperLoopProg_no_fullCertificates
#print axioms realLoop_entry_walkCert_accepted_2G
#print axioms helper_blocks_walkFree
end Walk2G

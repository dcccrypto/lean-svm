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
/-! Row 3 (account-walk stride) at lean-svm HEAD 31d837a (HEAD): no SpillProgCert / FullCursor/FullReplay certificate can
    exist for the `parseIxOnly` loop. Private checker defs are copied verbatim and tied to `checkSpillProgFrame` by `rfl`. -/
set_option autoImplicit false
namespace StrideHead
open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.SpillTransfer LeanSVM.Compiler.SpillReachability
open LeanSVM.Compiler.RuntimeFrameSafety LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramMachine LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.StrictElfDischarge LeanSVM.Compiler.StrictElfDischargeCursor

abbrev AccessFn := Nat → Int → Int → Nat → SpillEnv → List (Int × Int) → Stmt → Bool
/-- the private `stepSpillStmtWith` / `runSpillStmtsWith` of SpillReachability.lean, referenced directly -/
abbrev runP := pconst% runSpillStmtsWith
abbrev stepP := pconst% stepSpillStmtWith
theorem runP_nil (acc : AccessFn) (cert : SpillProgCert) (u : Nat) (lo hi : Int) (sa : Nat)
    (st : SpillEnv × List (Int × Int)) : runP acc cert u lo hi sa st [] = some st := rfl
theorem runP_cons (acc : AccessFn) (cert : SpillProgCert) (u : Nat) (lo hi : Int) (sa : Nat)
    (st : SpillEnv × List (Int × Int)) (s : Stmt) (rest : List Stmt) :
    runP acc cert u lo hi sa st (s :: rest) =
      (stepP acc cert u lo hi sa st s).bind (runP acc cert u lo hi sa · rest) := rfl
def blockW (acc : AccessFn) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
    (fc : SpillFuncCert) (stackAllocBytes : Nat) (blocks : Array Block) (b : Block) : Bool :=
  match (lookupKey fc.blocks b.id).bind
      (fun e => runP acc cert u spLo spHi stackAllocBytes (e, blockWritten fc b.id) b.stmts.toList) with
  | none => false | some exitSt => checkSpillTerm fc blocks exitSt b.term
def funcW (acc : AccessFn) (cert : SpillProgCert) (u : Nat) (spLo spHi : Int)
    (fc : SpillFuncCert) (f : Func) : Bool :=
  decide (fc.summary.calleeParams = f.params) &&
  writtenLe fc.summary.calleeInit (blockWritten fc 0) &&
  fc.summary.calleeWrites.all (fun iv => decide (iv.2 ≤ -4096)) &&
  (match lookupKey fc.blocks 0 with | some e => fc.summary.calleeEntry.le e | none => false) &&
  f.blocks.toList.all (blockW acc cert u spLo spHi fc f.stackAllocBytes f.blocks)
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

theorem checkSpillProg_eq (initStackSp : Int) (maxDepth : Nat) (cert : SpillProgCert) (p : Program) :
    checkSpillProg cert p initStackSp maxDepth =
      progW (fun _ lo hi sa e w s => match s with | .call _ _ _ => w.isEmpty | _ => checkSpillAccess lo hi cert.frameLo sa e s 0) maxDepth initStackSp cert p := by
  unfold checkSpillProg
  rfl

theorem t_block (acc : AccessFn) (cert : SpillProgCert) (u : Nat) (lo hi : Int) (fc : SpillFuncCert) (sa : Nat) (bl : Array Block) (b : Block) :
    blockW acc cert u lo hi fc sa bl b = (pconst% checkSpillBlockWith) acc cert u lo hi fc sa bl b := rfl
theorem t_func (acc : AccessFn) (cert : SpillProgCert) (u : Nat) (lo hi : Int) (fc : SpillFuncCert) (f : Func) :
    funcW acc cert u lo hi fc f = (pconst% checkSpillFuncWith) acc cert u lo hi fc f := rfl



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



theorem blockW_true {acc cert u lo hi fc sa bl b} (h : blockW acc cert u lo hi fc sa bl b = true) :
    ∃ e exit, lookupKey fc.blocks b.id = some e ∧
      runP acc cert u lo hi sa (e, blockWritten fc b.id) b.stmts.toList = some exit ∧
      checkSpillTerm fc bl exit b.term = true := by
  unfold blockW at h
  cases hl : lookupKey fc.blocks b.id with
  | none => simp [hl] at h
  | some e =>
    cases hr : runP acc cert u lo hi sa (e, blockWritten fc b.id) b.stmts.toList with
    | none => simp [hl, hr] at h
    | some exit => simp only [hl, hr, Option.bind_some] at h; exact ⟨e, exit, rfl, hr, h⟩

theorem edge_true {fc bl env w tgt args} (h : checkEdgeTo fc bl env w tgt args = true) :
    ∃ tb tgtEnv, findBlock? bl.toList tgt = some tb ∧ lookupKey fc.blocks tgt = some tgtEnv ∧
      (bindSpillParams env tb.params args).le tgtEnv = true := by
  unfold checkEdgeTo at h
  cases h1 : findBlock? bl.toList tgt with
  | none => simp [h1] at h
  | some tb =>
    cases h2 : lookupKey fc.blocks tgt with
    | none => simp [h1, h2] at h
    | some te =>
      simp only [h1, h2, checkSpillEdge, Bool.and_eq_true] at h
      exact ⟨tb, te, rfl, rfl, h.1.2⟩


theorem stepP_plain (acc : AccessFn) (cert : SpillProgCert) (u : Nat) (lo hi : Int) (sa : Nat)
    (st : SpillEnv × List (Int × Int)) (s : Stmt)
    (hc : ∀ d fl a, s ≠ Stmt.call d fl a) (hs : ∀ d y z, s ≠ Stmt.syscall d y z) :
    stepP acc cert u lo hi sa st s =
      (if checkSpillStmtRange lo hi cert.frameLo sa st.1
            (spillStmtEnvRange lo hi cert.frameLo sa st.1 s) s && acc u lo hi sa st.1 st.2 s
        then some (spillStmtEnvRange lo hi cert.frameLo sa st.1 s,
                   writtenAfterStmt lo hi cert.frameLo sa st.1 st.2 s) else none) := by
  cases s with
  | call d fl a => exact absurd rfl (hc d fl a)
  | syscall d y z => exact absurd rfl (hs d y z)
  | _ => rfl

theorem stepP_env {acc cert u lo hi sa st} {s : Stmt} {r : SpillEnv × List (Int × Int)}
    (hc : ∀ d fl a, s ≠ Stmt.call d fl a) (hs : ∀ d y z, s ≠ Stmt.syscall d y z)
    (h : stepP acc cert u lo hi sa st s = some r) :
    r.1 = spillStmtEnvRange lo hi cert.frameLo sa st.1 s ∧ acc u lo hi sa st.1 st.2 s = true := by
  rw [stepP_plain acc cert u lo hi sa st s hc hs] at h
  split at h
  · rename_i hb
    simp only [Bool.and_eq_true] at hb
    exact ⟨by rw [← Option.some.inj h], hb.2⟩
  · cases h


def plainB : Stmt → Bool | .call .. => false | .syscall .. => false | _ => true
theorem plain_of {s : Stmt} (h : plainB s = true) :
    (∀ d fl a, s ≠ Stmt.call d fl a) ∧ (∀ d y z, s ≠ Stmt.syscall d y z) := by
  cases s <;> simp [plainB] at h ⊢ <;> exact ⟨fun _ _ _ h' => by cases h', fun _ _ _ h' => by cases h'⟩

theorem runP_env {acc : AccessFn} {cert : SpillProgCert} {u : Nat} {lo hi : Int} {sa : Nat} :
    ∀ (l : List Stmt) (st : SpillEnv × List (Int × Int)) (r : SpillEnv × List (Int × Int)),
      (∀ s ∈ l, plainB s = true) →
      runP acc cert u lo hi sa st l = some r →
      r.1 = l.foldl (spillStmtEnvRange lo hi cert.frameLo sa) st.1
  | [], st, r, _, h => by rw [runP_nil] at h; rw [← Option.some.inj h]; rfl
  | s :: rest, st, r, hp, h => by
    rw [runP_cons] at h
    cases hs : stepP acc cert u lo hi sa st s with
    | none => simp [hs] at h
    | some st' =>
      simp only [hs, Option.bind_some] at h
      have h1 := (stepP_env (plain_of (hp s (by simp))).1 (plain_of (hp s (by simp))).2 hs).1
      have ih := runP_env rest st' r (fun s' hs' => hp s' (by simp [hs'])) h
      rw [ih, h1]; rfl

theorem runP_load_unknown {acc : AccessFn} {cert : SpillProgCert} {u : Nat} {lo hi : Int} {sa : Nat}
    (hAcc : ∀ u lo hi sa e w sz d r o, e.get r = .unknown → acc u lo hi sa e w (.load sz d r o) = false)
    (st : SpillEnv × List (Int × Int)) (sz d r o) (rest : List Stmt) (hU : st.1.get r = .unknown) {x} :
    runP acc cert u lo hi sa st (.load sz d r o :: rest) = some x → False := by
  intro h
  rw [runP_cons] at h
  rw [stepP_plain acc cert u lo hi sa st _ (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h),
    hAcc _ _ _ _ _ _ _ _ _ _ hU] at h
  simp at h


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

theorem stride_funcW_false (acc : AccessFn)
    (hAcc : ∀ u lo hi sa e w sz d r o, e.get r = .unknown → acc u lo hi sa e w (.load sz d r o) = false)
    (cert : SpillProgCert) (u : Nat) (lo hi : Int) (fc : SpillFuncCert) (f : Func) (hL : HasLoop f) :
    funcW acc cert u lo hi fc f = false := by
  cases hT : funcW acc cert u lo hi fc f with
  | false => rfl
  | true =>
  exfalso
  have hAll : ∀ b ∈ f.blocks.toList,
      blockW acc cert u lo hi fc f.stackAllocBytes f.blocks b = true := by
    unfold funcW at hT
    simp only [Bool.and_eq_true, List.all_eq_true] at hT
    exact hT.2
  -- block 7: v26 = v5 + (((load) + 10343) & -8) is `.unknown`
  obtain ⟨e7, x7, k7, r7, t7⟩ := blockW_true (hAll LB7 hL.m7)
  have k7' : lookupKey fc.blocks 7 = some e7 := k7
  have r7' : runP acc cert u lo hi f.stackAllocBytes (e7, blockWritten fc 7)
      [.load .b8 21 5 80, .binImm .add64 23 21 10343, .binImm .and64 25 23 (-8), .binOp .add64 26 5 25]
      = some x7 := r7
  have hx7 := runP_env _ _ _ (by decide) r7'
  have hv26 : x7.1.get 26 = .unknown := by
    rw [hx7]
    simp [List.foldl, spillStmtEnvRange, SpillEnv.get, SpillEnv.set, SpillEnv.getList, spillBinTransfer, spillAddr]
  have t7' : checkEdgeTo fc f.blocks x7.1 x7.2 5 #[26] = true := t7
  obtain ⟨tb5, e5, f5, k5e, le5⟩ := edge_true t7'
  rw [hL.f5] at f5
  cases f5
  have e5_12 : e5.get 12 = .unknown :=
    spillEnv_get_of_le_unknown le5 (by simpa [LB1, LB5, LB7, LB8, parseIxLoopFunc, bindSpillParams, SpillEnv.get, SpillEnv.set, SpillEnv.getList] using hv26)
  -- block 5: params #[12], no stmts, jmp 8
  obtain ⟨e5b, x5, k5, r5, t5⟩ := blockW_true (hAll LB5 hL.m5)
  have k5' : lookupKey fc.blocks 5 = some e5b := k5
  have hE5 : e5b = e5 := Option.some.inj (k5'.symm.trans k5e)
  subst hE5
  have r5' : runP acc cert u lo hi f.stackAllocBytes (e5b, blockWritten fc 5) [] = some x5 := r5
  rw [runP_nil] at r5'
  have hx5 : x5 = (e5b, blockWritten fc 5) := (Option.some.inj r5').symm
  have t5' : checkEdgeTo fc f.blocks x5.1 x5.2 8 #[] = true := t5
  obtain ⟨tb8, e8, f8, k8e, le8⟩ := edge_true t5'
  rw [hL.f8] at f8
  cases f8
  have e8_12 : e8.get 12 = .unknown :=
    spillEnv_get_of_le_unknown le8 (by simpa [LB1, LB5, LB7, LB8, parseIxLoopFunc, bindSpillParams, hx5] using e5_12)
  -- block 8: v29 = v6 - 1, jmp 1 #[12, 29]
  obtain ⟨e8b, x8, k8, r8, t8⟩ := blockW_true (hAll LB8 hL.m8)
  have k8' : lookupKey fc.blocks 8 = some e8b := k8
  have hE8 : e8b = e8 := Option.some.inj (k8'.symm.trans k8e)
  subst hE8
  have r8' : runP acc cert u lo hi f.stackAllocBytes (e8b, blockWritten fc 8) [.binImm .add64 29 6 (-1)] = some x8 := r8
  have hx8 := runP_env _ _ _ (by decide) r8'
  have hx8_12 : x8.1.get 12 = .unknown := by
    rw [hx8]
    simpa [List.foldl, spillStmtEnvRange, SpillEnv.get, SpillEnv.set, SpillEnv.getList] using e8_12
  have t8' : checkEdgeTo fc f.blocks x8.1 x8.2 1 #[12, 29] = true := t8
  obtain ⟨tb1, e1, f1, k1e, le1⟩ := edge_true t8'
  rw [hL.f1] at f1
  cases f1
  have e1_5 : e1.get 5 = .unknown :=
    spillEnv_get_of_le_unknown le1 (by simpa [LB1, LB5, LB7, LB8, parseIxLoopFunc, bindSpillParams, SpillEnv.get, SpillEnv.set, SpillEnv.getList] using hx8_12)
  -- block 1: no stmts, br to 3 / 10
  obtain ⟨e1b, x1, k1, r1, t1⟩ := blockW_true (hAll LB1 hL.m1)
  have k1' : lookupKey fc.blocks 1 = some e1b := k1
  have hE1 : e1b = e1 := Option.some.inj (k1'.symm.trans k1e)
  subst hE1
  have r1' : runP acc cert u lo hi f.stackAllocBytes (e1b, blockWritten fc 1) [] = some x1 := r1
  rw [runP_nil] at r1'
  have hx1 : x1 = (e1b, blockWritten fc 1) := (Option.some.inj r1').symm
  have t1' : (checkEdgeTo fc f.blocks (spillRefineBranch x1.1 LB1.term true) x1.2 3 #[] &&
      checkEdgeTo fc f.blocks (spillRefineBranch x1.1 LB1.term false) x1.2 10 #[]) = true := t1
  rw [Bool.and_eq_true] at t1'
  obtain ⟨tb10, e10, f10, k10e, le10⟩ := edge_true t1'.2
  obtain ⟨b10, m10, id10, par10, ⟨rest, hrest⟩, f10'⟩ := hL.ex10
  rw [f10'] at f10
  have hb10 : tb10 = b10 := (Option.some.inj f10).symm
  rw [hb10, par10] at le10
  have hRef5 : (spillRefineBranch x1.1 LB1.term false).get 5 = .unknown := by
    have : x1.1.get 5 = .unknown := by rw [hx1]; exact e1_5
    simpa [LB1, parseIxLoopFunc, spillRefineBranch, spillRefineVar, SpillEnv.get, SpillEnv.set, SpillEnv.getList] using this
  have e10_5 : e10.get 5 = .unknown :=
    spillEnv_get_of_le_unknown le10 (by simpa [bindSpillParams] using hRef5)
  -- block 10: load [v5 + 0] through an `.unknown` pointer is rejected by the access check
  obtain ⟨e10b, x10, k10, r10, t10⟩ := blockW_true (hAll b10 m10)
  have k10' : lookupKey fc.blocks 10 = some e10b := id10 ▸ k10
  have hE10 : e10b = e10 := Option.some.inj (k10'.symm.trans k10e)
  subst hE10
  rw [hrest] at r10
  have r10' : runP acc cert u lo hi f.stackAllocBytes (e10b, blockWritten fc b10.id) (.load .b8 31 5 0 :: rest) = some x10 := r10
  exact runP_load_unknown hAcc (e10b, blockWritten fc b10.id) .b8 31 5 0 rest e10_5 r10'

theorem progW_entry (acc : AccessFn) (md : Nat) (i : Int) (cert : SpillProgCert) (p : Program)
    (h : progW acc md i cert p = true) :
    ∃ lo hi, funcW acc cert 0 lo hi cert.entry p.entry = true := by
  unfold progW at h
  generalize nodeSpBounds i (depthsOfNode p md 0) = b at h
  obtain ⟨lo, hi⟩ := b
  simp only [Bool.and_eq_true] at h
  exact ⟨lo, hi, h.1.2⟩

theorem parseIxLoop_no_spillCert_head :
    (∀ cert initSp maxDepth, checkSpillProg cert parseIxLoopProg initSp maxDepth = false) ∧
    (∀ fcert ec hs initSp cert, checkSpillProgFrame fcert ec hs initSp cert parseIxLoopProg = false) := by
  constructor
  · intro cert initSp maxDepth
    rw [checkSpillProg_eq]
    cases hT : progW (fun _ lo hi sa e w s => match s with | .call _ _ _ => w.isEmpty | _ => checkSpillAccess lo hi cert.frameLo sa e s 0) maxDepth initSp cert
        parseIxLoopProg with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨lo, hi, h⟩ := progW_entry _ _ _ _ _ hT
      rw [show parseIxLoopProg.entry = parseIxLoopFunc from rfl,
        stride_funcW_false (fun _ lo hi sa e w s => match s with | .call _ _ _ => w.isEmpty | _ => checkSpillAccess lo hi cert.frameLo sa e s 0)
          (fun u lo hi sa e w sz d r o hU => by
            simp [checkSpillAccess, spillAccessOk, spillShiftAddrRange, hU, spillAddr, spillWritable]
            cases sz <;> decide) cert 0 lo hi cert.entry parseIxLoopFunc HasLoop_parseIxLoopFunc] at h
      cases h
  · intro fcert ec hs initSp cert
    rw [checkSpillProgFrame_eq]
    cases hT : progW (fun u lo hi sa e w s =>
        checkSpillAccessFrame lo hi cert.frameLo sa parseIxLoopProg.rodata.size
          (ancSpillIntervals parseIxLoopProg fcert ec hs u) (allReachSpillIntervalsFor parseIxLoopProg fcert ec hs u) e w s)
        fcert.maxDepth initSp cert parseIxLoopProg with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨lo, hi, h⟩ := progW_entry _ _ _ _ _ hT
      rw [show parseIxLoopProg.entry = parseIxLoopFunc from rfl,
        stride_funcW_false _ (fun u lo hi sa e w sz d r o hU => by
            simp [checkSpillAccessFrame, spillAccessOkFrameRel, spillShiftAddrRange, hU, spillAddr, spillWritable]
            cases sz <;> decide) cert 0 lo hi cert.entry parseIxLoopFunc HasLoop_parseIxLoopFunc] at h
      cases h

/-- No `FullCursorReplayCertificate` / `FullReplayCertificate` has this loop as its optimised program. -/
theorem parseIxLoop_no_fullCertificates :
    (∀ c : FullCursorReplayCertificate, c.optReplay.optProg ≠ parseIxLoopProg) ∧
    (∀ c : FullReplayCertificate, c.optReplay.optProg ≠ parseIxLoopProg) := by
  refine ⟨fun c hEq => ?_, fun c hEq => ?_⟩
  · have hT := c.hSpillProgFrame
    rw [hEq, parseIxLoop_no_spillCert_head.2] at hT
    cases hT
  · have hT := c.hSpillProgFrame
    rw [hEq, parseIxLoop_no_spillCert_head.2] at hT
    cases hT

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

/-- Any program containing the account-walk loop in its entry, or in a helper that is called within
    `maxDepth`, fails `checkSpillProgFrame` for every certificate. -/
theorem checkSpillProgFrame_false_of_loop (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert)
    (initSp : Int) (cert : SpillProgCert) (p : Program)
    (hL : HasLoop p.entry ∨ ∃ j hf, p.helpers[j]? = some hf ∧ HasLoop hf ∧
      (depthsOfNode p fcert.maxDepth (j + 1)).isEmpty = false) :
    checkSpillProgFrame fcert ec hs initSp cert p = false := by
  rw [checkSpillProgFrame_eq]
  have hAcc : ∀ u lo hi sa e w sz d r o, e.get r = .unknown →
      (fun u lo hi sa e w s =>
        checkSpillAccessFrame lo hi cert.frameLo sa p.rodata.size
          (ancSpillIntervals p fcert ec hs u) (allReachSpillIntervalsFor p fcert ec hs u) e w s)
        u lo hi sa e w (.load sz d r o) = false := fun u lo hi sa e w sz d r o hU => by
    simp [checkSpillAccessFrame, spillAccessOkFrameRel, spillShiftAddrRange, hU, spillAddr, spillWritable]
    cases sz <;> decide
  cases hT : progW (fun u lo hi sa e w s =>
        checkSpillAccessFrame lo hi cert.frameLo sa p.rodata.size
          (ancSpillIntervals p fcert ec hs u) (allReachSpillIntervalsFor p fcert ec hs u) e w s)
        fcert.maxDepth initSp cert p with
  | false => rfl
  | true =>
    exfalso
    rcases hL with hE | ⟨j, hf, hj, hLoop, hd⟩
    · obtain ⟨lo, hi, h⟩ := progW_entry _ _ _ _ _ hT
      rw [stride_funcW_false _ hAcc cert 0 lo hi cert.entry p.entry hE] at h
      cases h
    · obtain ⟨hfc, lo, hi, h⟩ := progW_helper _ _ _ _ _ hT j hf hj hd
      rw [stride_funcW_false _ hAcc cert (j + 1) lo hi hfc hf hLoop] at h
      cases h

theorem noFullCertificate_of_loop (p : Program)
    (hL : ∀ fcert : FrameLayoutCert, HasLoop p.entry ∨ ∃ j hf, p.helpers[j]? = some hf ∧ HasLoop hf ∧
      (depthsOfNode p fcert.maxDepth (j + 1)).isEmpty = false) :
    (∀ c : FullCursorReplayCertificate, c.optReplay.optProg ≠ p) ∧
    (∀ c : FullReplayCertificate, c.optReplay.optProg ≠ p) := by
  refine ⟨fun c hEq => ?_, fun c hEq => ?_⟩
  · have hT := c.hSpillProgFrame
    rw [hEq, checkSpillProgFrame_false_of_loop _ _ _ _ _ p (hL _)] at hT
    cases hT
  · have hT := c.hSpillProgFrame
    rw [hEq, checkSpillProgFrame_false_of_loop _ _ _ _ _ p (hL _)] at hT
    cases hT

#print axioms checkSpillProgFrame_false_of_loop
#print axioms noFullCertificate_of_loop
#print axioms parseIxLoop_no_spillCert_head
#print axioms parseIxLoop_no_fullCertificates

end StrideHead

/-
  LeanSVM.Compiler.MachineReplayCalls (`lean-svm#173`): each call is checked once, where it stands.

  `checkBlockWithCallsL` checks a call against the live registers of every place in the function with the same
  statement, so each call walks the whole function: quadratic in a function with many calls. Here a block checks
  a call at its own place only. When all blocks of the function pass, every place has been checked, which is
  what `checkBlockWithCallsL` asks (`blocks_of_own`).
-/
import LeanSVM.Compiler.MachineReplayFastMirrors

set_option autoImplicit false

deriving instance ReflBEq, LawfulBEq for LeanSVM.SBPF.MemSize
deriving instance ReflBEq, LawfulBEq for LeanSVM.Compiler.BinOp
deriving instance ReflBEq, LawfulBEq for LeanSVM.Compiler.CmpOp
deriving instance ReflBEq, LawfulBEq for LeanSVM.Compiler.Stmt

namespace LeanSVM.Compiler.MachineReplayFast

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramBlockRefinement
open LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramEndToEnd

/-- `checkStatementL` with a call checked at this place only. -/
def checkOwnStatementL (p : Program) (f : Func) (total : Nat) (ls : LocTable) (s : Stmt) (la : List VReg) :
    Bool :=
  if callLike s then checkCallRefinementAtL p (alignedBaseStack f.stackAllocBytes) total ls la s
  else stmtOkL f total ls s la

/-- `checkBodyWithCallsL` with each call checked at its place only. -/
def checkOwnBodyL (p : Program) (f : Func) (total : Nat) (ls : LocTable) :
    List Stmt → List VReg → Option (List VReg)
  | [], live => some live
  | s :: rest, live =>
    match checkOwnBodyL p f total ls rest live with
    | none => none
    | some mid => if checkOwnStatementL p f total ls s mid then some (liveBeforeStmt s mid) else none

/-- The registers live before a block's terminator. -/
def liveOutL (outCert : List (BlockId × List VReg)) (b : Block) : List VReg :=
  lookupLiveL outCert b.id ++ b.term.directUses.filter (fun u => !(lookupLiveL outCert b.id).contains u)

/-- `checkBlockWithCallsL` with each call checked at its place only. -/
def checkOwnBlockL (p : Program) (f : Func) (total : Nat) (outCert : List (BlockId × List VReg))
    (ls : LocTable) (b : Block) : Bool :=
  let bOut := liveOutL outCert b
  bOut.all (vregLocValidL (alignedBaseStack f.stackAllocBytes) total ls) &&
  (checkOwnBodyL p f total ls b.stmts.toList bOut).isSome

private theorem ownBody_cons {p : Program} {f : Func} {total : Nat} {ls : LocTable} {s : Stmt}
    {rest : List Stmt} {live before : List VReg}
    (h : checkOwnBodyL p f total ls (s :: rest) live = some before) :
    ∃ mid, checkOwnBodyL p f total ls rest live = some mid ∧
      checkOwnStatementL p f total ls s mid = true ∧ before = liveBeforeStmt s mid := by
  cases hr : checkOwnBodyL p f total ls rest live with
  | none => simp [checkOwnBodyL, hr] at h
  | some mid =>
    by_cases hs : checkOwnStatementL p f total ls s mid = true
    · simp only [checkOwnBodyL, hr, hs, ↓reduceIte, Option.some.injEq] at h
      exact ⟨mid, rfl, hs, h.symm⟩
    · simp [checkOwnBodyL, hr, hs] at h

private theorem liveAftersIn_snoc (s t : Stmt) (xs : List Stmt) (live : List VReg) :
    liveAftersIn s (xs ++ [t]) live = liveAftersIn s xs live ++
      (if t == s then [xs.foldl (fun l x => liveBeforeStmt x l) live] else []) := by
  induction xs generalizing live with
  | nil => simp [liveAftersIn]
  | cons x xs ih =>
    simp only [List.cons_append, liveAftersIn, ih, List.foldl_cons, List.append_assoc]

private theorem liveAftersIn_ne_nil {s : Stmt} {xs : List Stmt} (h : s ∈ xs) (live : List VReg) :
    liveAftersIn s xs live ≠ [] := by
  induction xs generalizing live with
  | nil => exact (nomatch h)
  | cons x xs ih =>
    unfold liveAftersIn
    rcases List.mem_cons.mp h with rfl | h
    · simp only [BEq.rfl, ↓reduceIte, List.cons_append, ne_eq, reduceCtorEq, not_false_eq_true]
    · exact fun e => ih h _ (List.append_eq_nil_iff.mp e).2

/-- The walk over a block checks each call at every place of the block where it stands. -/
private theorem own_places {p : Program} {f : Func} {total : Nat} {ls : LocTable} (ss : List Stmt)
    (live before : List VReg) (h : checkOwnBodyL p f total ls ss live = some before) :
    before = ss.reverse.foldl (fun l x => liveBeforeStmt x l) live ∧
    ∀ s, callLike s = true → ∀ la ∈ liveAftersIn s ss.reverse live,
      checkCallRefinementAtL p (alignedBaseStack f.stackAllocBytes) total ls la s = true := by
  induction ss generalizing before with
  | nil =>
    simp only [checkOwnBodyL, Option.some.injEq] at h
    exact ⟨h.symm, fun _ _ _ hla => (nomatch hla)⟩
  | cons x rest ih =>
    obtain ⟨mid, hmid, hx, rfl⟩ := ownBody_cons h
    obtain ⟨hlive, hplaces⟩ := ih mid hmid
    refine ⟨?_, fun s hs la hla => ?_⟩
    · rw [List.reverse_cons, List.foldl_append, ← hlive]
      rfl
    · rw [List.reverse_cons, liveAftersIn_snoc, ← hlive] at hla
      rcases List.mem_append.mp hla with before | here
      · exact hplaces s hs la before
      · by_cases hxs : (x == s) = true
        · rw [ite_eq_left hxs] at here
          rw [List.mem_singleton.mp here]
          rw [eq_of_beq hxs] at hx
          simpa only [checkOwnStatementL, hs, ↓reduceIte] using hx
        · rw [ite_eq_right hxs] at here
          exact (nomatch here)

/-- When every block passes with its calls checked at their places, every block passes with its calls checked at
    all places of the function. -/
theorem blocks_of_own {p : Program} {f : Func} {ob : Array Block} {total : Nat}
    {outCert : List (BlockId × List VReg)} {ls : LocTable}
    (h : ∀ b ∈ ob.toList, checkOwnBlockL p f total outCert ls b = true) :
    ∀ b ∈ ob.toList, checkBlockWithCallsL p f ob total outCert ls b = true := by
  have calls : ∀ s, callLike s = true → (∃ b ∈ ob.toList, s ∈ b.stmts.toList) →
      checkCallRefinementL p (alignedBaseStack f.stackAllocBytes) total ob outCert ls s = true := by
    intro s hs ⟨b, hb, hsb⟩
    unfold checkCallRefinementL
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true]
    refine ⟨fun e => ?_, fun la hla => ?_⟩
    · unfold callLiveAftersL at e
      exact liveAftersIn_ne_nil (List.mem_reverse.mpr hsb) _ (List.flatMap_eq_nil_iff.mp e b hb)
    · unfold callLiveAftersL at hla
      obtain ⟨c, hc, hla⟩ := List.mem_flatMap.mp hla
      have own := (Bool.and_eq_true_iff.mp (h c hc)).2
      obtain ⟨before, hbefore⟩ := Option.isSome_iff_exists.mp own
      exact (own_places _ _ before hbefore).2 s hs la hla
  intro b hb
  have hown := Bool.and_eq_true_iff.mp (h b hb)
  unfold checkBlockWithCallsL
  refine Bool.and_eq_true_iff.mpr ⟨hown.1, ?_⟩
  have body : ∀ (ss : List Stmt) (live : List VReg), (∀ s ∈ ss, s ∈ b.stmts.toList) →
      ∀ before, checkOwnBodyL p f total ls ss live = some before →
        checkBodyWithCallsL p f ob total outCert ls ss live = some before := by
    intro ss live
    induction ss with
    | nil => exact fun _ _ h => h
    | cons s rest ih =>
      intro hin before hbefore
      obtain ⟨mid, hmid, hs, rfl⟩ := ownBody_cons hbefore
      have hstmt : checkStatementL p f ob total outCert ls s mid = true := by
        unfold checkStatementL
        unfold checkOwnStatementL at hs
        by_cases hc : callLike s = true
        · simp only [hc, ↓reduceIte, Bool.and_eq_true] at hs ⊢
          exact ⟨calls s hc ⟨b, hb, hin s (List.mem_cons_self ..)⟩, hs⟩
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hs ⊢
          exact hs
      simp only [checkBodyWithCallsL, ih (fun t ht => hin t (List.mem_cons_of_mem _ ht)) mid hmid, hstmt,
        ↓reduceIte]
  obtain ⟨before, hbefore⟩ := Option.isSome_iff_exists.mp hown.2
  exact Option.isSome_iff_exists.mpr ⟨before, body _ _ (fun _ h => h) before hbefore⟩

end LeanSVM.Compiler.MachineReplayFast

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.MachineReplayFast."

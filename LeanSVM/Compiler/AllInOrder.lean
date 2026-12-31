/-
  LeanSVM.Compiler.AllInOrder (`lean-svm#173`): is every fact of one list implied by another, for the kernel.

  A fact check asks of each fact a block expects whether the facts its predecessor leaves imply it. A large
  function has hundreds of facts on an edge, and looking for each of them from the start of the list costs the
  square. The expected facts mostly are facts of the predecessor in the same order, so they are looked for from
  where the last one was found, and only one that is not there is asked about on its own.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler

variable {α : Type} [BEq α] [LawfulBEq α]

/-- What follows the first `x`. -/
def afterFirst (x : α) : List α → Option (List α)
  | [] => none
  | y :: ys => if x == y then some ys else afterFirst x ys

/-- `xs.all holds`, where `holds` is true of every element of `rest`. -/
def allInOrder (holds : α → Bool) : List α → List α → Bool
  | _, [] => true
  | rest, x :: xs =>
    match afterFirst x rest with
    | some rest' => allInOrder holds rest' xs
    | none => holds x && allInOrder holds rest xs

theorem afterFirst_some {x : α} : ∀ {l rest : List α}, afterFirst x l = some rest → x ∈ l ∧ ∀ y ∈ rest, y ∈ l
  | [], _, h => by cases h
  | y :: ys, rest, h => by
    unfold afterFirst at h
    split at h
    · rename_i e
      cases h
      exact ⟨by simp [eq_of_beq e], fun z hz => List.mem_cons_of_mem _ hz⟩
    · have ih := afterFirst_some h
      exact ⟨List.mem_cons_of_mem _ ih.1, fun z hz => List.mem_cons_of_mem _ (ih.2 z hz)⟩

theorem allInOrder_eq (holds : α → Bool) (xs rest : List α) (held : ∀ y ∈ rest, holds y = true) :
    allInOrder holds rest xs = xs.all holds := by
  induction xs generalizing rest with
  | nil => rfl
  | cons x xs ih =>
    unfold allInOrder
    rw [List.all_cons]
    split
    · rename_i rest' found
      have ⟨mem, sub⟩ := afterFirst_some found
      rw [ih rest' (fun y hy => held y (sub y hy)), held x mem, Bool.true_and]
    · rw [ih rest held]

end LeanSVM.Compiler

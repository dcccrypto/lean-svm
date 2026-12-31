/-
  LeanSVM.Compiler.SameArr
  Array equality for checks that the kernel evaluates.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler

/-- `a == b` through the lists. `Array.isEqv` reads both sides by index, and in the kernel every
read walks the list, so `==` and `=` on arrays cost the square of the length there. -/
def sameArr {α : Type} [BEq α] (a b : Array α) : Bool := a.toList == b.toList

theorem sameArr_iff {α : Type} [BEq α] [LawfulBEq α] (a b : Array α) : sameArr a b = true ↔ a = b := by
  unfold sameArr
  rw [beq_iff_eq, Array.toList_inj]

end LeanSVM.Compiler

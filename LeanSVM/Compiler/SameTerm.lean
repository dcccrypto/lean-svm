/-
  A comparison of terminators that the kernel can run: their argument lists are arrays (`SameArr`).
-/
import LeanSVM.Compiler.IR
import LeanSVM.Compiler.SameArr

set_option autoImplicit false

namespace LeanSVM.Compiler

/-- `t = u`. -/
def sameTerm : Term → Term → Bool
  | .jmp t a, .jmp t' a' => t == t' && sameArr a a'
  | .br c t a e b, .br c' t' a' e' b' => c == c' && t == t' && sameArr a a' && e == e' && sameArr b b'
  | .brCmp o l r t a e b, .brCmp o' l' r' t' a' e' b' =>
      decide (o = o') && l == l' && r == r' && t == t' && sameArr a a' && e == e' && sameArr b b'
  | .brCmpImm o l i t a e b, .brCmpImm o' l' i' t' a' e' b' =>
      decide (o = o') && l == l' && i == i' && t == t' && sameArr a a' && e == e' && sameArr b b'
  | .ret v, .ret v' => v == v'
  | .unreach, .unreach => true
  | .retTagWord x y, .retTagWord x' y' => x == x' && y == y'
  | _, _ => false

theorem sameTerm_iff (t u : Term) : sameTerm t u = true ↔ t = u := by
  cases t <;> cases u <;> simp [sameTerm, sameArr_iff, and_assoc]

end LeanSVM.Compiler

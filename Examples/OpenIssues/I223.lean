import LeanSVM.Verify.Hygiene

namespace OI223

theorem underBound (n : Nat) : ∃ f : List Nat, ∀ j < n, f[j]? = some j :=
  ⟨List.range n, fun j h => by simp [h]⟩

end OI223

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "OI223"

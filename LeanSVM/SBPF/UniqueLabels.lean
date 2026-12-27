/-
  LeanSVM.SBPF.UniqueLabels (`lean-svm#173`): that no label occurs twice, for the kernel.

  `uniqueLabels` compares each name with every later one, and comparing strings costs the kernel time and
  memory. Here each name becomes a number once, and the numbers go into a search tree.
-/
import LeanSVM.SBPF.AssembleBridge
import LeanSVM.SBPF.LabelTable
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.SBPF.AssembleBridge

private theorem uniqueLabels_of_nodup : ∀ l : List String, l.Nodup → uniqueLabels l = true
  | [], _ => rfl
  | x :: rest, h => by
    have ⟨hx, hn⟩ := List.nodup_cons.mp h
    simp only [uniqueLabels, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨by simpa using hx, uniqueLabels_of_nodup rest hn⟩

theorem uniqueLabels_of_allNew (names : List String) (h : LabelTable.allNew names .leaf = true) :
    uniqueLabels names = true :=
  uniqueLabels_of_nodup names (LabelTable.nodup_of_allNew names _ h).1

end LeanSVM.SBPF.AssembleBridge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.AssembleBridge.uniqueLabels_of_allNew"

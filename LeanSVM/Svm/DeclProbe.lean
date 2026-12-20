import LeanSVM.Svm.Decl
import LeanSVM.Svm.Checker

/-! Probe: does `Svm.Checker` rule 2 accept a program whose `Impl` uses the DSL via `Svm.Decl`? -/

open Lean Elab Command
open LeanSVM.Svm.Decl

namespace DeclProbe

def Impl.spec : AccountSpec (Fin 1) := { writable := true }

def Audit.SpecWritable : Prop := ∀ n : Nat, Impl.spec.writable = true ∨ n = n
def Audit.SpecWritableNV : Prop := ∃ n : Nat, Impl.spec.writable = true ∧ n = 0
def Audit.AllPromises : Prop := Audit.SpecWritable ∧ Audit.SpecWritableNV
theorem Proofs.audit_complete : Audit.AllPromises := ⟨fun _ => Or.inl rfl, ⟨0, rfl, rfl⟩⟩

end DeclProbe

#eval show CommandElabM Unit from do
  let errs ← LeanSVM.Svm.Checker.collectAuditErrors `DeclProbe (allowInMemory := true)
  logInfo s!"DECLPROBE errors ({errs.length}): {errs.filter (fun e => (e.splitOn "REACH").length > 1)}"

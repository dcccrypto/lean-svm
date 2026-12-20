import LeanSVM.Svm.Checker
import LeanSVM.Svm.ForgeDemo.Proofs
import LeanSVM.Verify.Hygiene

/-! Repro: the audit checker and the hygiene audit accept a forged `audit_complete`,
    and a kernel-checked theorem then derives `False` from it with standard axioms only. -/

set_option autoImplicit false

namespace LeanSVM.Svm.ForgeDemoCheck

open Lean Elab Command
open LeanSVM.Svm LeanSVM.Svm.ForgeDemo

-- (1) All 5 rules pass: no error is logged (the build fails on any error).
#audit_check LeanSVM.Svm.ForgeDemo

-- (2) Programmatic: zero errors, promises/witnesses = 1/1.
#eval show CommandElabM Unit from do
  let rep ← LeanSVM.Svm.Checker.collectAuditReport `LeanSVM.Svm.ForgeDemo
  unless rep.errors.isEmpty do throwError s!"checker rejected: {rep.errors}"
  logInfo s!"FORGE: checker accepted, {rep.summary}"

-- (3) Hygiene audit of the Proofs namespace passes too.
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.ForgeDemo.Proofs."

-- (4) Alice holds 10 lamports in the vault and withdraws 1,000; the promise says she can't.
def wd : World := fun _ => ⟨fun _ db => .ok db, fun _ _ _ h => by
  injection h with hEq
  subst hEq
  intro k
  exact ⟨fun _ => ⟨rfl, rfl⟩, fun hNe => absurd rfl hNe⟩⟩

def aliceIx : Ix :=
  { prog := keyOf 1, keys := #[keyOf 2, keyOf 3], signer := #[false, true],
    writable := #[true, true], data := bytesOf 8 [(0, 8, 1000)], slot := 1 }

def vaultDb : Db := fun _ => ⟨keyOf 1, 10, ByteArray.empty⟩

theorem alice_withdraw_ok :
    Impl.dispatch wd aliceIx vaultDb = .ok (applyE aliceIx vaultDb Impl.withdraw.effs vaultDb) := by
  rfl

theorem boom : False := by
  have h := Proofs.audit_complete.1 wd aliceIx vaultDb _ alice_withdraw_ok
  have h1000 : rd aliceIx.data 0 8 = 1000 := by rfl
  have h10 : (vaultDb (aliceIx.key 0)).lamports = 10 := by rfl
  omega

/-- info: 'LeanSVM.Svm.ForgeDemoCheck.boom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boom

-- (5) The kernel rejects the same declaration when it is actually checked.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let some ci := env.find? `LeanSVM.Svm.ForgeDemo.Proofs.audit_complete | throwError "missing"
  let val ← match ci with
    | .thmInfo t => pure t.value
    | _ => throwError "audit_complete is not a theorem"
  let decl := Declaration.thmDecl
    { name := `LeanSVM.Svm.ForgeDemoCheck.recheck, levelParams := ci.levelParams, type := ci.type, value := val }
  let accepted ← match env.toKernelEnv.addDecl {} decl with
    | .ok _ => pure true
    | .error e =>
      logInfo m!"FORGE: kernel rejects audit_complete on re-check: {e.toMessageData {}}"
      pure false
  if accepted then throwError "kernel accepted the forged proof"

end LeanSVM.Svm.ForgeDemoCheck

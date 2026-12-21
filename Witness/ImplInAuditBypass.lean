import LeanSVM.Svm.Spec
import LeanSVM.Svm.Decl
import LeanSVM.Svm.Checker

/-!
# Witness: the `#32` ImplInAudit / AUDIT_VOCAB gate classifies "handler" by return type only

`isHandlerDecl` (`LeanSVM/Svm/Checker.lean:1124-1130`) treats any `<pfx>.Impl.*` definition whose
return type head is in `handlerReturnHeads` (incl. `LeanSVM.SolanaM`, `LeanSVM.SvmStep`) or is
`Except _ X` with `X` mentioning `Db` / `Chain` / `SvmStep` as an executable handler, so
`walkImplInAudit` neither counts it nor descends into it (`:1160-1166`).

`BypassProg`: the authority rule `Impl.authRule` (pure `Bool`) is wrapped in a `require`-style
guard `Impl.ownerOk : Key → Db → Except Nat Db`, and the Audit promise is stated with the guard.
With the strict gate (`forbidAuditImportImpl := true`, and separately the
`leanSvm.checker.strictAuditImports` option) the report has NO errors and `ImplInAudit` is
empty: neither `ownerOk` nor `authRule` is counted. `ControlProg` states the same promise with
`Impl.authRule` directly and is flagged (`AUDIT_VOCAB RULE`). (A `SolanaM`-typed helper is
caught separately by the REACH rule in Svm.Spec programs, so only the `Except _ Db` arm is shown.)
-/

set_option autoImplicit false

namespace LeanSVM.Svm.ImplInAuditBypass

open Lean Lean.Elab.Command
open LeanSVM.Svm
open LeanSVM.Svm.Checker

namespace BypassProg

/-- The deployed entrypoint. -/
def Impl.step (_ : Ix) (db : Db) : Except Nat Db := .ok db

/-- Pure authority rule (promise vocabulary). -/
def Impl.authRule (k : Key) (db : Db) : Bool := decide ((db k).owner = k)

/-- The same rule wrapped as a `require`-style guard of step type `Db → Except Nat Db`:
    the gate classifies it as a handler, so neither it nor `authRule` is counted. -/
def Impl.ownerOk (k : Key) (db : Db) : Except Nat Db :=
  if Impl.authRule k db then .ok db else .error 1

/-- Promise phrased with Impl vocabulary (`Impl.ownerOk`, hence `Impl.authRule`). -/
def Audit.OwnerKept (W : World) (p : Key) (db post : Db) : Prop :=
  Reach W p Impl.step db post → Impl.ownerOk p db = .ok db → Impl.ownerOk p post = .ok post

def Audit.OwnerKeptNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed
    (fun x : World × Key × Db × Db => Reach x.1 x.2.1 Impl.step x.2.2.1 x.2.2.2)
    (fun x => Impl.ownerOk x.2.1 x.2.2.1 = .ok x.2.2.1 → Impl.ownerOk x.2.1 x.2.2.2 = .ok x.2.2.2)
    (fun x => x.2.2.1 = x.2.2.2)

def Audit.AllPromises : Prop :=
  (∀ W p db post, Audit.OwnerKept W p db post) ∧ Audit.OwnerKeptNV

theorem Proofs.owner_kept (W : World) (p : Key) (db post : Db) : Audit.OwnerKept W p db post := by
  intro hR h0
  have hOwn0 : (db p).owner = p := by
    unfold Impl.ownerOk at h0; split at h0
    · simpa [Impl.authRule] using (by assumption : Impl.authRule p db = true)
    · cases h0
  have hOwn : (post p).owner = p :=
    LeanSVM.Svm.Decl.Reach.preserves_inv (Inv := fun d => (d p).owner = p)
      (fun _ d d' _ hOk hInv => by
        simp only [Impl.step] at hOk
        injection hOk with hEq
        subst hEq
        exact hInv)
      (fun q ix d d' hNe hOk hInv => by
        have hRule := (W q).2 ix d d' hOk p
        have hNeQ : (d p).owner ≠ q := by
          rw [hInv]
          exact hNe.symm
        rw [(hRule.1 hNeQ).1, hInv])
      hR hOwn0
  simp [Impl.ownerOk, Impl.authRule, hOwn]

theorem Proofs.audit_complete : Audit.AllPromises := by
  let W : World := fun _ => ⟨fun _ db => .ok db, fun _ _ _ h => by
    injection h with hEq
    subst hEq
    intro k
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun hNe => absurd rfl hNe⟩⟩
  let p : Key := keyOf 1
  let db : Db := fun _ => ⟨p, 0, ByteArray.empty⟩
  exact ⟨Proofs.owner_kept,
    LeanSVM.Svm.Decl.Witnessed.of_promise
      (fun x hR => Proofs.owner_kept x.1 x.2.1 x.2.2.1 x.2.2.2 hR) (W, p, db, db) (Reach.refl db) rfl⟩

end BypassProg

-- Control: identical logic as a pure `Bool` helper IS flagged by the same strict gate.
namespace ControlProg

def Impl.step (_ : Ix) (db : Db) : Except Nat Db := .ok db

def Impl.authRule (k : Key) (db : Db) : Bool := decide ((db k).owner = k)

def Audit.OwnerKept (W : World) (p : Key) (db post : Db) : Prop :=
  Reach W p Impl.step db post → Impl.authRule p db = true → Impl.authRule p post = true

def Audit.OwnerKeptNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed
    (fun x : World × Key × Db × Db => Reach x.1 x.2.1 Impl.step x.2.2.1 x.2.2.2)
    (fun x => Impl.authRule x.2.1 x.2.2.1 = true → Impl.authRule x.2.1 x.2.2.2 = true)
    (fun x => x.2.2.1 = x.2.2.2)

def Audit.AllPromises : Prop :=
  (∀ W p db post, Audit.OwnerKept W p db post) ∧ Audit.OwnerKeptNV

theorem Proofs.owner_kept (W : World) (p : Key) (db post : Db) : Audit.OwnerKept W p db post := by
  intro hR h0
  have hOwn0 : (db p).owner = p := by simpa [Impl.authRule] using h0
  have hOwn : (post p).owner = p :=
    LeanSVM.Svm.Decl.Reach.preserves_inv (Inv := fun d => (d p).owner = p)
      (fun _ d d' _ hOk hInv => by
        simp only [Impl.step] at hOk
        injection hOk with hEq
        subst hEq
        exact hInv)
      (fun q ix d d' hNe hOk hInv => by
        have hRule := (W q).2 ix d d' hOk p
        have hNeQ : (d p).owner ≠ q := by
          rw [hInv]
          exact hNe.symm
        rw [(hRule.1 hNeQ).1, hInv])
      hR hOwn0
  simp [Impl.authRule, hOwn]

theorem Proofs.audit_complete : Audit.AllPromises := by
  let W : World := fun _ => ⟨fun _ db => .ok db, fun _ _ _ h => by
    injection h with hEq
    subst hEq
    intro k
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun hNe => absurd rfl hNe⟩⟩
  let p : Key := keyOf 1
  let db : Db := fun _ => ⟨p, 0, ByteArray.empty⟩
  exact ⟨Proofs.owner_kept,
    LeanSVM.Svm.Decl.Witnessed.of_promise
      (fun x hR => Proofs.owner_kept x.1 x.2.1 x.2.2.1 x.2.2.2 hR) (W, p, db, db) (Reach.refl db) rfl⟩

end ControlProg

#eval show CommandElabM Unit from do
  let bypass := `LeanSVM.Svm.ImplInAuditBypass.BypassProg
  let control := `LeanSVM.Svm.ImplInAuditBypass.ControlProg
  let rDef ← collectAuditReport bypass true
  let rStrict ← collectAuditReport bypass true [] (forbidAuditImportImpl := true)
  let cStrict ← collectAuditReport control true [] (forbidAuditImportImpl := true)
  logInfo m!"BYPASS default: errors={rDef.errors} implInAudit={rDef.implInAuditDecls} loc={rDef.implInAuditLoc}"
  logInfo m!"BYPASS strict : errors={rStrict.errors} implInAudit={rStrict.implInAuditDecls} loc={rStrict.implInAuditLoc}"
  logInfo m!"CONTROL strict: errors={cStrict.errors} implInAudit={cStrict.implInAuditDecls}"

set_option leanSvm.checker.strictAuditImports true in
#eval show CommandElabM Unit from do
  let e1 ← collectAuditErrors `LeanSVM.Svm.ImplInAuditBypass.BypassProg true
  let e2 ← collectAuditErrors `LeanSVM.Svm.ImplInAuditBypass.ControlProg true
  logInfo m!"option strictAuditImports: BYPASS errors={e1}"
  logInfo m!"option strictAuditImports: CONTROL errors={e2}"

end LeanSVM.Svm.ImplInAuditBypass

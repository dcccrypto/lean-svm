import LeanSVM.Svm.Spec
import LeanSVM.Svm.Decl
import LeanSVM.Svm.Checker
set_option autoImplicit false
namespace LeanSVM.Svm.ImplInAuditVariants
open Lean Lean.Elab.Command
open LeanSVM.Svm
open LeanSVM.Svm.Checker

namespace Control

def Impl.step (_ : Ix) (db : Db) : Except Nat Db := .ok db
def Impl.authRule (k : Key) (db : Db) : Bool := decide ((db k).owner = k)

def Impl.ownerOk (k : Key) (db : Db) : Except Nat Db :=
  if Impl.authRule k db then .ok db else .error 1
def Audit.OwnerKept (W : World) (p : Key) (db post : Db) : Prop :=
  Reach W p Impl.step db post → Impl.ownerOk p db = Except.ok db → Impl.ownerOk p post = Except.ok post
def Audit.OwnerKeptNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed
    (fun x : World × Key × Db × Db => Reach x.1 x.2.1 Impl.step x.2.2.1 x.2.2.2)
    (fun x => Impl.ownerOk x.2.1 x.2.2.1 = Except.ok x.2.2.1 → Impl.ownerOk x.2.1 x.2.2.2 = Except.ok x.2.2.2)
    (fun x => x.2.2.1 = x.2.2.2)
def Audit.AllPromises : Prop :=
  (∀ W p db post, Audit.OwnerKept W p db post) ∧ Audit.OwnerKeptNV
theorem Proofs.guard_iff (k : Key) (d : Db) : Impl.ownerOk k d = Except.ok d ↔ (d k).owner = k := by
  by_cases h : (d k).owner = k <;> simp [Impl.ownerOk, Impl.authRule, h]
theorem Proofs.owner_kept (W : World) (p : Key) (db post : Db) : Audit.OwnerKept W p db post := by
  intro hR h0
  have hOwn0 : (db p).owner = p := (Proofs.guard_iff p db).mp h0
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
  exact (Proofs.guard_iff p post).mpr hOwn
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
end Control

namespace VDispatchName

def Impl.step (_ : Ix) (db : Db) : Except Nat Db := .ok db
def Impl.authRule (k : Key) (db : Db) : Bool := decide ((db k).owner = k)

def Impl.dispatch (k : Key) (db : Db) : Except Nat Db :=
  if Impl.authRule k db then .ok db else .error 1
def Audit.OwnerKept (W : World) (p : Key) (db post : Db) : Prop :=
  Reach W p Impl.step db post → Impl.dispatch p db = Except.ok db → Impl.dispatch p post = Except.ok post
def Audit.OwnerKeptNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed
    (fun x : World × Key × Db × Db => Reach x.1 x.2.1 Impl.step x.2.2.1 x.2.2.2)
    (fun x => Impl.dispatch x.2.1 x.2.2.1 = Except.ok x.2.2.1 → Impl.dispatch x.2.1 x.2.2.2 = Except.ok x.2.2.2)
    (fun x => x.2.2.1 = x.2.2.2)
def Audit.AllPromises : Prop :=
  (∀ W p db post, Audit.OwnerKept W p db post) ∧ Audit.OwnerKeptNV
theorem Proofs.guard_iff (k : Key) (d : Db) : Impl.dispatch k d = Except.ok d ↔ (d k).owner = k := by
  by_cases h : (d k).owner = k <;> simp [Impl.dispatch, Impl.authRule, h]
theorem Proofs.owner_kept (W : World) (p : Key) (db post : Db) : Audit.OwnerKept W p db post := by
  intro hR h0
  have hOwn0 : (db p).owner = p := (Proofs.guard_iff p db).mp h0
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
  exact (Proofs.guard_iff p post).mpr hOwn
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
end VDispatchName

namespace VEntrypointName

def Impl.step (_ : Ix) (db : Db) : Except Nat Db := .ok db
def Impl.authRule (k : Key) (db : Db) : Bool := decide ((db k).owner = k)

def Impl.entrypoint (k : Key) (db : Db) : Except Nat Db :=
  if Impl.authRule k db then .ok db else .error 1
def Audit.OwnerKept (W : World) (p : Key) (db post : Db) : Prop :=
  Reach W p Impl.step db post → Impl.entrypoint p db = Except.ok db → Impl.entrypoint p post = Except.ok post
def Audit.OwnerKeptNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed
    (fun x : World × Key × Db × Db => Reach x.1 x.2.1 Impl.step x.2.2.1 x.2.2.2)
    (fun x => Impl.entrypoint x.2.1 x.2.2.1 = Except.ok x.2.2.1 → Impl.entrypoint x.2.1 x.2.2.2 = Except.ok x.2.2.2)
    (fun x => x.2.2.1 = x.2.2.2)
def Audit.AllPromises : Prop :=
  (∀ W p db post, Audit.OwnerKept W p db post) ∧ Audit.OwnerKeptNV
theorem Proofs.guard_iff (k : Key) (d : Db) : Impl.entrypoint k d = Except.ok d ↔ (d k).owner = k := by
  by_cases h : (d k).owner = k <;> simp [Impl.entrypoint, Impl.authRule, h]
theorem Proofs.owner_kept (W : World) (p : Key) (db post : Db) : Audit.OwnerKept W p db post := by
  intro hR h0
  have hOwn0 : (db p).owner = p := (Proofs.guard_iff p db).mp h0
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
  exact (Proofs.guard_iff p post).mpr hOwn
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
end VEntrypointName

namespace VNestedDispatch

def Impl.step (_ : Ix) (db : Db) : Except Nat Db := .ok db
def Impl.authRule (k : Key) (db : Db) : Bool := decide ((db k).owner = k)

def Impl.Auth.dispatch (k : Key) (db : Db) : Except Nat Db :=
  if Impl.authRule k db then .ok db else .error 1
def Audit.OwnerKept (W : World) (p : Key) (db post : Db) : Prop :=
  Reach W p Impl.step db post → Impl.Auth.dispatch p db = Except.ok db → Impl.Auth.dispatch p post = Except.ok post
def Audit.OwnerKeptNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed
    (fun x : World × Key × Db × Db => Reach x.1 x.2.1 Impl.step x.2.2.1 x.2.2.2)
    (fun x => Impl.Auth.dispatch x.2.1 x.2.2.1 = Except.ok x.2.2.1 → Impl.Auth.dispatch x.2.1 x.2.2.2 = Except.ok x.2.2.2)
    (fun x => x.2.2.1 = x.2.2.2)
def Audit.AllPromises : Prop :=
  (∀ W p db post, Audit.OwnerKept W p db post) ∧ Audit.OwnerKeptNV
theorem Proofs.guard_iff (k : Key) (d : Db) : Impl.Auth.dispatch k d = Except.ok d ↔ (d k).owner = k := by
  by_cases h : (d k).owner = k <;> simp [Impl.Auth.dispatch, Impl.authRule, h]
theorem Proofs.owner_kept (W : World) (p : Key) (db post : Db) : Audit.OwnerKept W p db post := by
  intro hR h0
  have hOwn0 : (db p).owner = p := (Proofs.guard_iff p db).mp h0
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
  exact (Proofs.guard_iff p post).mpr hOwn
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
end VNestedDispatch

namespace VSvmHandlerAttr

def Impl.step (_ : Ix) (db : Db) : Except Nat Db := .ok db
def Impl.authRule (k : Key) (db : Db) : Bool := decide ((db k).owner = k)

@[svm_handler]
def Impl.ownerOk (k : Key) (db : Db) : Except Nat Db :=
  if Impl.authRule k db then .ok db else .error 1
def Audit.OwnerKept (W : World) (p : Key) (db post : Db) : Prop :=
  Reach W p Impl.step db post → Impl.ownerOk p db = Except.ok db → Impl.ownerOk p post = Except.ok post
def Audit.OwnerKeptNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed
    (fun x : World × Key × Db × Db => Reach x.1 x.2.1 Impl.step x.2.2.1 x.2.2.2)
    (fun x => Impl.ownerOk x.2.1 x.2.2.1 = Except.ok x.2.2.1 → Impl.ownerOk x.2.1 x.2.2.2 = Except.ok x.2.2.2)
    (fun x => x.2.2.1 = x.2.2.2)
def Audit.AllPromises : Prop :=
  (∀ W p db post, Audit.OwnerKept W p db post) ∧ Audit.OwnerKeptNV
theorem Proofs.guard_iff (k : Key) (d : Db) : Impl.ownerOk k d = Except.ok d ↔ (d k).owner = k := by
  by_cases h : (d k).owner = k <;> simp [Impl.ownerOk, Impl.authRule, h]
theorem Proofs.owner_kept (W : World) (p : Key) (db post : Db) : Audit.OwnerKept W p db post := by
  intro hR h0
  have hOwn0 : (db p).owner = p := (Proofs.guard_iff p db).mp h0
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
  exact (Proofs.guard_iff p post).mpr hOwn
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
end VSvmHandlerAttr

namespace VAbbrev
abbrev Impl.Res := Except Nat Db
def Impl.step (_ : Ix) (db : Db) : Except Nat Db := .ok db
def Impl.authRule (k : Key) (db : Db) : Bool := decide ((db k).owner = k)

def Impl.ownerOk (k : Key) (db : Db) : Impl.Res :=
  if Impl.authRule k db then .ok db else .error 1
def Audit.OwnerKept (W : World) (p : Key) (db post : Db) : Prop :=
  Reach W p Impl.step db post → Impl.ownerOk p db = Except.ok db → Impl.ownerOk p post = Except.ok post
def Audit.OwnerKeptNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed
    (fun x : World × Key × Db × Db => Reach x.1 x.2.1 Impl.step x.2.2.1 x.2.2.2)
    (fun x => Impl.ownerOk x.2.1 x.2.2.1 = Except.ok x.2.2.1 → Impl.ownerOk x.2.1 x.2.2.2 = Except.ok x.2.2.2)
    (fun x => x.2.2.1 = x.2.2.2)
def Audit.AllPromises : Prop :=
  (∀ W p db post, Audit.OwnerKept W p db post) ∧ Audit.OwnerKeptNV
theorem Proofs.guard_iff (k : Key) (d : Db) : Impl.ownerOk k d = Except.ok d ↔ (d k).owner = k := by
  by_cases h : (d k).owner = k <;> simp [Impl.ownerOk, Impl.authRule, h]
theorem Proofs.owner_kept (W : World) (p : Key) (db post : Db) : Audit.OwnerKept W p db post := by
  intro hR h0
  have hOwn0 : (db p).owner = p := (Proofs.guard_iff p db).mp h0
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
  exact (Proofs.guard_iff p post).mpr hOwn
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
end VAbbrev

namespace VOption

def Impl.step (_ : Ix) (db : Db) : Except Nat Db := .ok db
def Impl.authRule (k : Key) (db : Db) : Bool := decide ((db k).owner = k)

def Impl.ownerOk (k : Key) (db : Db) : Option Db :=
  if Impl.authRule k db then some db else none
def Audit.OwnerKept (W : World) (p : Key) (db post : Db) : Prop :=
  Reach W p Impl.step db post → Impl.ownerOk p db = some db → Impl.ownerOk p post = some post
def Audit.OwnerKeptNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed
    (fun x : World × Key × Db × Db => Reach x.1 x.2.1 Impl.step x.2.2.1 x.2.2.2)
    (fun x => Impl.ownerOk x.2.1 x.2.2.1 = some x.2.2.1 → Impl.ownerOk x.2.1 x.2.2.2 = some x.2.2.2)
    (fun x => x.2.2.1 = x.2.2.2)
def Audit.AllPromises : Prop :=
  (∀ W p db post, Audit.OwnerKept W p db post) ∧ Audit.OwnerKeptNV
theorem Proofs.guard_iff (k : Key) (d : Db) : Impl.ownerOk k d = some d ↔ (d k).owner = k := by
  by_cases h : (d k).owner = k <;> simp [Impl.ownerOk, Impl.authRule, h]
theorem Proofs.owner_kept (W : World) (p : Key) (db post : Db) : Audit.OwnerKept W p db post := by
  intro hR h0
  have hOwn0 : (db p).owner = p := (Proofs.guard_iff p db).mp h0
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
  exact (Proofs.guard_iff p post).mpr hOwn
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
end VOption

namespace VDispatchOption

def Impl.step (_ : Ix) (db : Db) : Except Nat Db := .ok db
def Impl.authRule (k : Key) (db : Db) : Bool := decide ((db k).owner = k)

def Impl.dispatch (k : Key) (db : Db) : Option Db :=
  if Impl.authRule k db then some db else none
def Audit.OwnerKept (W : World) (p : Key) (db post : Db) : Prop :=
  Reach W p Impl.step db post → Impl.dispatch p db = some db → Impl.dispatch p post = some post
def Audit.OwnerKeptNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed
    (fun x : World × Key × Db × Db => Reach x.1 x.2.1 Impl.step x.2.2.1 x.2.2.2)
    (fun x => Impl.dispatch x.2.1 x.2.2.1 = some x.2.2.1 → Impl.dispatch x.2.1 x.2.2.2 = some x.2.2.2)
    (fun x => x.2.2.1 = x.2.2.2)
def Audit.AllPromises : Prop :=
  (∀ W p db post, Audit.OwnerKept W p db post) ∧ Audit.OwnerKeptNV
theorem Proofs.guard_iff (k : Key) (d : Db) : Impl.dispatch k d = some d ↔ (d k).owner = k := by
  by_cases h : (d k).owner = k <;> simp [Impl.dispatch, Impl.authRule, h]
theorem Proofs.owner_kept (W : World) (p : Key) (db post : Db) : Audit.OwnerKept W p db post := by
  intro hR h0
  have hOwn0 : (db p).owner = p := (Proofs.guard_iff p db).mp h0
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
  exact (Proofs.guard_iff p post).mpr hOwn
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
end VDispatchOption

namespace VLetMatch

def Impl.step (_ : Ix) (db : Db) : Except Nat Db := .ok db
def Impl.authRule (k : Key) (db : Db) : Bool := decide ((db k).owner = k)

def Impl.ownerOk (k : Key) (db : Db) : Except Nat Db :=
  let r := Impl.authRule k db
  match r with
  | true => .ok db
  | false => .error 1
def Audit.OwnerKept (W : World) (p : Key) (db post : Db) : Prop :=
  Reach W p Impl.step db post → Impl.ownerOk p db = Except.ok db → Impl.ownerOk p post = Except.ok post
def Audit.OwnerKeptNV : Prop :=
  LeanSVM.Svm.Decl.Witnessed
    (fun x : World × Key × Db × Db => Reach x.1 x.2.1 Impl.step x.2.2.1 x.2.2.2)
    (fun x => Impl.ownerOk x.2.1 x.2.2.1 = Except.ok x.2.2.1 → Impl.ownerOk x.2.1 x.2.2.2 = Except.ok x.2.2.2)
    (fun x => x.2.2.1 = x.2.2.2)
def Audit.AllPromises : Prop :=
  (∀ W p db post, Audit.OwnerKept W p db post) ∧ Audit.OwnerKeptNV
theorem Proofs.guard_iff (k : Key) (d : Db) : Impl.ownerOk k d = Except.ok d ↔ (d k).owner = k := by
  by_cases h : (d k).owner = k <;> simp [Impl.ownerOk, Impl.authRule, h]
theorem Proofs.owner_kept (W : World) (p : Key) (db post : Db) : Audit.OwnerKept W p db post := by
  intro hR h0
  have hOwn0 : (db p).owner = p := (Proofs.guard_iff p db).mp h0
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
  exact (Proofs.guard_iff p post).mpr hOwn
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
end VLetMatch

namespace VReachProg
def Impl.step (_ : Ix) (db : Db) : Except Nat Db := .ok db
def Impl.authRule (k : Key) (db : Db) : Bool := decide ((db k).owner = k)
def Impl.authGate (ix : Ix) (db : Db) : Except Nat Db :=
  if Impl.authRule ix.prog db then .ok db else .error 1
def Audit.P1 (W : World) (p : Key) (db post : Db) : Prop := Reach W p Impl.step db post → True
def Audit.P2 (W : World) (p : Key) (db post : Db) : Prop := Step W p Impl.authGate db post → True
def Audit.AllPromises : Prop := (∀ W p db post, Audit.P1 W p db post) ∧ (∀ W p db post, Audit.P2 W p db post)
theorem Proofs.audit_complete : Audit.AllPromises := ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
end VReachProg


#eval show CommandElabM Unit from do
  let r ← collectAuditReport `LeanSVM.Svm.ImplInAuditVariants.Control true [] (forbidAuditImportImpl := true)
  logInfo m!"Control: errors={r.errors} implInAudit={r.implInAuditDecls} loc={r.implInAuditLoc}"
  let r ← collectAuditReport `LeanSVM.Svm.ImplInAuditVariants.VDispatchName true [] (forbidAuditImportImpl := true)
  logInfo m!"VDispatchName: errors={r.errors} implInAudit={r.implInAuditDecls} loc={r.implInAuditLoc}"
  let r ← collectAuditReport `LeanSVM.Svm.ImplInAuditVariants.VEntrypointName true [] (forbidAuditImportImpl := true)
  logInfo m!"VEntrypointName: errors={r.errors} implInAudit={r.implInAuditDecls} loc={r.implInAuditLoc}"
  let r ← collectAuditReport `LeanSVM.Svm.ImplInAuditVariants.VNestedDispatch true [] (forbidAuditImportImpl := true)
  logInfo m!"VNestedDispatch: errors={r.errors} implInAudit={r.implInAuditDecls} loc={r.implInAuditLoc}"
  let r ← collectAuditReport `LeanSVM.Svm.ImplInAuditVariants.VSvmHandlerAttr true [] (forbidAuditImportImpl := true)
  logInfo m!"VSvmHandlerAttr: errors={r.errors} implInAudit={r.implInAuditDecls} loc={r.implInAuditLoc}"
  let r ← collectAuditReport `LeanSVM.Svm.ImplInAuditVariants.VAbbrev true [] (forbidAuditImportImpl := true)
  logInfo m!"VAbbrev: errors={r.errors} implInAudit={r.implInAuditDecls} loc={r.implInAuditLoc}"
  let r ← collectAuditReport `LeanSVM.Svm.ImplInAuditVariants.VOption true [] (forbidAuditImportImpl := true)
  logInfo m!"VOption: errors={r.errors} implInAudit={r.implInAuditDecls} loc={r.implInAuditLoc}"
  let r ← collectAuditReport `LeanSVM.Svm.ImplInAuditVariants.VDispatchOption true [] (forbidAuditImportImpl := true)
  logInfo m!"VDispatchOption: errors={r.errors} implInAudit={r.implInAuditDecls} loc={r.implInAuditLoc}"
  let r ← collectAuditReport `LeanSVM.Svm.ImplInAuditVariants.VLetMatch true [] (forbidAuditImportImpl := true)
  logInfo m!"VLetMatch: errors={r.errors} implInAudit={r.implInAuditDecls} loc={r.implInAuditLoc}"
  let r ← collectAuditReport `LeanSVM.Svm.ImplInAuditVariants.VReachProg true [] (forbidAuditImportImpl := true)
  logInfo m!"VReachProg: errors={r.errors} implInAudit={r.implInAuditDecls} loc={r.implInAuditLoc}"
end LeanSVM.Svm.ImplInAuditVariants

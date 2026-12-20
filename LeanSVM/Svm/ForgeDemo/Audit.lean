import LeanSVM.Svm.Spec
import LeanSVM.Svm.ForgeDemo.Impl

set_option autoImplicit false

namespace LeanSVM.Svm.ForgeDemo

open LeanSVM.Svm

/-- A successful withdraw never takes more lamports than the vault holds. (False for `Impl`.) -/
def Audit.NoOverdraw : Prop :=
  ∀ (Wd : World) (ix : Ix) (db post : Db),
    Impl.dispatch Wd ix db = .ok post → rd ix.data 0 8 ≤ (db (ix.key 0)).lamports

/-- Non-vacuity witness: some withdraw succeeds within the vault balance. -/
def Audit.NoOverdrawNV : Prop :=
  ∃ (Wd : World) (ix : Ix) (db post : Db),
    Impl.dispatch Wd ix db = .ok post ∧ rd ix.data 0 8 ≤ (db (ix.key 0)).lamports

def Audit.AllPromises : Prop := Audit.NoOverdraw ∧ Audit.NoOverdrawNV

end LeanSVM.Svm.ForgeDemo

import LeanSVM.Svm.Spec

/-! Repro program (audit-surface layout): a vault withdraw with a missing balance check. -/

set_option autoImplicit false

namespace LeanSVM.Svm.ForgeDemo

open LeanSVM.Svm

/-- Withdraw `u64 ix[0..8]` lamports from the vault (slot 0) to the signer (slot 1).
    BUG: there is no `amount ≤ vault.lamports` check. -/
def Impl.withdraw : H :=
  { checks := [(.nAccsGe 2, 1), (.signer 1, 2)]
    effs := [.lam 0 (.sub (.lam 0) (.arg 0 8)), .lam 1 (.add (.lam 1) (.arg 0 8))] }

def Impl.dispatch (Wd : World) (ix : Ix) (db : Db) : Except Nat Db :=
  run Wd Impl.withdraw ix db

end LeanSVM.Svm.ForgeDemo

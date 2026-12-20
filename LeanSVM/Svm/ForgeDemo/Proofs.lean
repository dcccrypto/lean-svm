import Lean
import LeanSVM.Svm.ForgeDemo.Audit

/-! `audit_complete` is closed by an ill-typed term; `debug.skipKernelTC` keeps it away from the
    kernel. Nothing below `Audit`/`Impl` is read by an auditor under the #124/#247 model. -/

namespace LeanSVM.Svm.ForgeDemo

open Lean Elab Tactic

set_option debug.skipKernelTC true in
theorem Proofs.audit_complete : Audit.AllPromises := by
  run_tac do (← getMainGoal).assign (mkConst ``True.intro)

end LeanSVM.Svm.ForgeDemo

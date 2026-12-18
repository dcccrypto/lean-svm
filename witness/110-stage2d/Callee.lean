import LeanSVM.Compiler.StrictElfDischarge
import LeanSVM.Compiler.StrictElfDischargeCursor
import LeanSVM.Verify.CalleeLink
set_option autoImplicit false
namespace CalleeExclusion
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.EntrypointSemantics

/-- Every CPI-callee state built by the model's own marshaler has `cpiBaselineMem = some _`
    (`CalleeLink.lean:187`), hence satisfies no `RuntimeInputContract` since `cpiBaselineNone` (336147f). -/
theorem calleeState_no_runtimeInputContract {calleeProgId : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {innerCpi : VerifyCpiHandler} {linkedProgs : List (List UInt8)}
    {innerRet : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)} {cs : SvmState}
    (h : marshalCpiCalleeStateWith calleeProgId mem inv innerCpi linkedProgs innerRet = some cs) (x : Input) :
    ¬ RuntimeInputContract x cs := by
  intro hc
  have h1 := hc.cpiBaselineNone
  have h2 : x.hostState = cs.toMeta := hc.inputRep.2.2
  unfold marshalCpiCalleeStateWith at h
  split at h
  · cases h
    rw [h2] at h1
    simp [SvmState.toMeta] at h1
  · cases h

#print axioms calleeState_no_runtimeInputContract
end CalleeExclusion

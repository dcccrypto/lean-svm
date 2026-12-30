import LeanSVM
open LeanSVM

namespace OI258

@[noinline] def pay (token src mint dst auth : AccountView) : SolanaM Unit := do
  CPI.checkTokenProg token
  CPI.tokenTransferChecked token src mint dst auth 1 0

def entry : Ptr → SolanaM Unit := fun input => do
  let (token, src, mint, dst, auth, _, _) ← Input.parse5 input
  Verify.StepLoop.steps (fun _ => pay token src mint dst auth) 0 3

end OI258

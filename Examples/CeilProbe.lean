/- Repro: `Math.mulDiv64Ceil` in an entry fails `lean-svm build --certify` (2 `helperRet` nodes rejected). -/
import LeanSVM
open LeanSVM
namespace Examples.CeilProbe
def ceilEntry (input : Ptr) : SolanaM Unit := do
  let (vault, _, ix, _) ← Input.parseStrict2 input
  let fee ← Math.mulDiv64Ceil (← loadU64 ix.ptr 0) (← loadU64 ix.ptr 8) (← loadU64 ix.ptr 16)
  storeU64 (AccountView.dataPtr vault) 8 fee
def floorEntry (input : Ptr) : SolanaM Unit := do
  let (vault, _, ix, _) ← Input.parseStrict2 input
  let fee ← Math.mulDiv64 (← loadU64 ix.ptr 0) (← loadU64 ix.ptr 8) (← loadU64 ix.ptr 16)
  storeU64 (AccountView.dataPtr vault) 8 fee
end Examples.CeilProbe

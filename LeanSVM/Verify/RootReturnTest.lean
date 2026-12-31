import LeanSVM.Verify.DslGenericEntry
import LeanSVM.Verify.DispatchRows
import LeanSVM.Input

/-!
`entry` and `pick` refuse with the same error. Lean binds the value once, so a refusal inside the inlined `pick` returns
a register that holds a constant, with no branch beside it. The lowering certificate accepts it from the register facts.
-/

open LeanSVM LeanSVM.Input

namespace LeanSVM.Verify.RootReturnTest
def a (input : Ptr) : SolanaM Unit := storeU8 input 0 1
def b (input : Ptr) : SolanaM Unit := storeU8 input 0 2

def pick (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 2) Err.invalidInstructionData
  let kind ← loadU8 ix.ptr 1
  unroll_entry [CheckedDispatch.selectOp] (CheckedDispatch.selectOp
    [((0 : UInt8), a), (1, b)] Err.invalidInstructionData kind input)

def entry (input : Ptr) : SolanaM Unit := do
  let (_, _, ix, _) ← parseIxOnly input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let op ← loadU8 ix.ptr 0
  unroll_entry [CheckedDispatch.selectOp] (CheckedDispatch.selectOp
    [((0 : UInt8), pick), (1, b)] Err.invalidArgument op input)
end LeanSVM.Verify.RootReturnTest

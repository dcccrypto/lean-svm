import LeanSVM
set_option autoImplicit false
namespace R2
open LeanSVM

structure M where
  accrued : UInt64
  over : Bool

@[inline] def readM (p : Ptr) (ours : Bool) : SolanaM M := do
  let m ← if ours then do
      let a ← loadU64 p 8
      let b ← loadU64 p 16
      pure ({ accrued := a, over := b == 1 } : M)
    else
      pure { accrued := 0, over := true }
  let c ← loadU64 p 24
  SolanaM.require (c != 3) 5
  storeU64 p 32 c
  return m

def entry (input : Ptr) : SolanaM Unit := do
  let x ← loadU64 input 0
  let m ← readM input (x == 1)
  SolanaM.require (!m.over) 7
  storeU64 input 8 (m.accrued + x)

end R2

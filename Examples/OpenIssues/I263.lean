import LeanSVM
open LeanSVM

namespace OI263

def divEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 8
  let b ← loadU64 input 16
  storeU32 input 24 (a.toUInt32 / b.toUInt32)

def widenEntry (input : Ptr) : SolanaM Unit := do
  let a ← loadU64 input 8
  let b ← loadU64 input 16
  storeU64 input 24 (a.toUInt16 >>> b.toUInt16).toUInt64

end OI263

import LeanSVM

set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-! Minimal repro: ONE early check, then > 32767 slots of straight-line code. lean-svm emits the failure
    blocks after the body, so the early `jeq .. , bbErr` has a forward offset > 32767.
    s0 = 1 store (lddw+stx = 3 slots); s_n = 2^n stores. s13 + s12 = 12288 stores = 36864 slots. -/

namespace ReproMin
open LeanSVM LeanSVM.Input

@[inline] def s0 (q : Ptr) (k : UInt64) : SolanaM Unit :=
  storeU64 q ((k &&& 63) * 8) (0x1122334455667788 + k * 0x10001)
@[inline] def s1 (q : Ptr) (k : UInt64) : SolanaM Unit := do
  s0 q k
  s0 q (k + 1)
@[inline] def s2 (q : Ptr) (k : UInt64) : SolanaM Unit := do
  s1 q k
  s1 q (k + 2)
@[inline] def s3 (q : Ptr) (k : UInt64) : SolanaM Unit := do
  s2 q k
  s2 q (k + 4)
@[inline] def s4 (q : Ptr) (k : UInt64) : SolanaM Unit := do
  s3 q k
  s3 q (k + 8)
@[inline] def s5 (q : Ptr) (k : UInt64) : SolanaM Unit := do
  s4 q k
  s4 q (k + 16)
@[inline] def s6 (q : Ptr) (k : UInt64) : SolanaM Unit := do
  s5 q k
  s5 q (k + 32)
@[inline] def s7 (q : Ptr) (k : UInt64) : SolanaM Unit := do
  s6 q k
  s6 q (k + 64)
@[inline] def s8 (q : Ptr) (k : UInt64) : SolanaM Unit := do
  s7 q k
  s7 q (k + 128)
@[inline] def s9 (q : Ptr) (k : UInt64) : SolanaM Unit := do
  s8 q k
  s8 q (k + 256)
@[inline] def s10 (q : Ptr) (k : UInt64) : SolanaM Unit := do
  s9 q k
  s9 q (k + 512)
@[inline] def s11 (q : Ptr) (k : UInt64) : SolanaM Unit := do
  s10 q k
  s10 q (k + 1024)
@[inline] def s12 (q : Ptr) (k : UInt64) : SolanaM Unit := do
  s11 q k
  s11 q (k + 2048)
@[inline] def s13 (q : Ptr) (k : UInt64) : SolanaM Unit := do
  s12 q k
  s12 q (k + 4096)

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (acc, ix, _) ← Input.parse1 input
  let c ← loadU64 ix.ptr 0
  SolanaM.require (c != 12345) 1000
  s13 (AccountView.dataPtr acc) 0
  s12 (AccountView.dataPtr acc) 8192

end ReproMin

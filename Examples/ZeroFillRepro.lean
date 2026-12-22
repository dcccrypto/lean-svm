/-
  Reads of a `stackAlloc` buffer whose length or address is bounded only by a branch.
  `SolanaM`: a fresh buffer is zero, so every entrypoint returns zeros.
  data = [n, pat] (u64 each); `dirty pat` first fills the frame the next helper reuses.
-/
import LeanSVM

open LeanSVM

namespace Examples.ZeroFillRepro

@[noinline] def dirty (pat : UInt64) : SolanaM Unit := do
  let b ← stackAlloc 64
  storeU64 b 0 pat; storeU64 b 8 pat; storeU64 b 16 pat; storeU64 b 24 pat
  storeU64 b 32 pat; storeU64 b 40 pat; storeU64 b 48 pat; storeU64 b 56 pat

/-- Syscall length known only inside the branch. -/
@[noinline] def retGuarded (n : UInt64) : SolanaM Unit := do
  let b ← stackAlloc 32
  if n <= 32 then setReturnData b n

/-- The usual idiom: `require`, then read. -/
@[noinline] def retRequired (n : UInt64) : SolanaM Unit := do
  let b ← stackAlloc 32
  SolanaM.require (n <= 32) Err.invalidInstructionData
  setReturnData b n

/-- Same with a constant length: control, must be zero-filled. -/
@[noinline] def retConst (n : UInt64) : SolanaM Unit := do
  let b ← stackAlloc 32
  if n <= 32 then setReturnData b 32

/-- Load at an index known only inside the branch. -/
@[noinline] def loadGuarded (n : UInt64) : SolanaM Unit := do
  let b ← stackAlloc 32
  let o ← stackAlloc 8
  if n <= 24 then
    let v ← rawLoadU64 (b + n)
    storeU64 o 0 v
    setReturnData o 8

/-- Read behind a parameter, bounded by a branch in the callee. -/
@[noinline] def emit (p n : UInt64) : SolanaM Unit := do
  if n <= 32 then setReturnData p n

@[noinline] def viaParam (n : UInt64) : SolanaM Unit := do
  let b ← stackAlloc 32
  emit b n

/-- "Is this buffer all zero?" with a guarded length. -/
@[noinline] def cmpGuarded (n : UInt64) : SolanaM Unit := do
  let z ← stackAlloc 32
  storeU64 z 0 0; storeU64 z 8 0; storeU64 z 16 0; storeU64 z 24 0
  let b ← stackAlloc 32
  let o ← stackAlloc 8
  if n <= 32 then
    sysMemcmp b z n o
    let r ← loadU32 o
    storeU64 o 0 (if r == 0 then 0 else 1)
    setReturnData o 8

/-- data = [n, pat]. -/
@[inline] def run (input : Ptr) (f : UInt64 → SolanaM Unit) : SolanaM Unit := do
  let nAcc ← rawLoadU64 input
  SolanaM.require (nAcc == 0) Err.invalidAccountData
  let ixLen ← loadU64 input 8
  SolanaM.require (ixLen >= 16) Err.invalidInstructionData
  let n ← loadU64 input 16
  let pat ← loadU64 input 24
  dirty pat
  f n

def eRet (input : Ptr) : SolanaM Unit := run input retGuarded
def eReq (input : Ptr) : SolanaM Unit := run input retRequired
def eConst (input : Ptr) : SolanaM Unit := run input retConst
def eLoad (input : Ptr) : SolanaM Unit := run input loadGuarded
def eParam (input : Ptr) : SolanaM Unit := run input viaParam
def eCmp (input : Ptr) : SolanaM Unit := run input cmpGuarded

end Examples.ZeroFillRepro

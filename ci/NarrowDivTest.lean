import LeanSVM

/-!
Division and remainder below 64 bits, and the widening of their results (lean-svm#263).
Each entry reads `a b : UInt64` and `s t : UInt8` from account data.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.NarrowDivTest

open LeanSVM

/-- The four operands, and the account data they came from. -/
@[inline] def withOperands (input : Ptr) (k : Ptr → UInt64 → UInt64 → UInt8 → UInt8 → SolanaM Unit) :
    SolanaM Unit := do
  let acc := Input.firstAccount input
  let data := AccountView.dataPtr acc
  let len ← AccountView.dataLen acc
  SolanaM.require (64 ≤ len) Err.invalidAccountData
  let a ← loadU64 data 0
  let b ← loadU64 data 8
  let s ← loadU8 data 16
  let t ← loadU8 data 17
  k data a b s t

def selfDiv8 (input : Ptr) : SolanaM Unit := withOperands input fun data _ _ s _ =>
  storeU8 data 24 (s / s)

def div8 (input : Ptr) : SolanaM Unit := withOperands input fun data _ _ s t =>
  storeU8 data 24 (s / t)

def div16 (input : Ptr) : SolanaM Unit := withOperands input fun data a b _ _ =>
  storeU16 data 24 (a.toUInt16 / b.toUInt16)

def div32 (input : Ptr) : SolanaM Unit := withOperands input fun data a b _ _ =>
  storeU32 data 24 (a.toUInt32 / b.toUInt32)

def div8Wide (input : Ptr) : SolanaM Unit := withOperands input fun data _ _ s t =>
  storeU64 data 24 (s / t).toUInt64

def div16Wide (input : Ptr) : SolanaM Unit := withOperands input fun data a b _ _ =>
  storeU64 data 24 (a.toUInt16 / b.toUInt16).toUInt64

def div32Wide (input : Ptr) : SolanaM Unit := withOperands input fun data a b _ _ =>
  storeU64 data 24 (a.toUInt32 / b.toUInt32).toUInt64

def div64 (input : Ptr) : SolanaM Unit := withOperands input fun data a b _ _ =>
  storeU64 data 24 (a / b)

def div64Lit (input : Ptr) : SolanaM Unit := withOperands input fun data a _ _ _ =>
  storeU64 data 24 (a / 10)

def div8Lit (input : Ptr) : SolanaM Unit := withOperands input fun data _ _ s _ =>
  storeU8 data 24 (s / 10)

def div16Lit (input : Ptr) : SolanaM Unit := withOperands input fun data a _ _ _ =>
  storeU16 data 24 (a.toUInt16 / 10)

def div32Lit (input : Ptr) : SolanaM Unit := withOperands input fun data a _ _ _ =>
  storeU32 data 24 (a.toUInt32 / 10)

def mod8 (input : Ptr) : SolanaM Unit := withOperands input fun data _ _ s t =>
  storeU8 data 24 (s % t)

def mod16 (input : Ptr) : SolanaM Unit := withOperands input fun data a b _ _ =>
  storeU16 data 24 (a.toUInt16 % b.toUInt16)

def mod32 (input : Ptr) : SolanaM Unit := withOperands input fun data a b _ _ =>
  storeU32 data 24 (a.toUInt32 % b.toUInt32)

def mod8Wide (input : Ptr) : SolanaM Unit := withOperands input fun data _ _ s t =>
  storeU64 data 24 (s % t).toUInt64

def mod16Wide (input : Ptr) : SolanaM Unit := withOperands input fun data a b _ _ =>
  storeU64 data 24 (a.toUInt16 % b.toUInt16).toUInt64

def mod32Wide (input : Ptr) : SolanaM Unit := withOperands input fun data a b _ _ =>
  storeU64 data 24 (a.toUInt32 % b.toUInt32).toUInt64

def mod64 (input : Ptr) : SolanaM Unit := withOperands input fun data a b _ _ =>
  storeU64 data 24 (a % b)

def mod64Lit (input : Ptr) : SolanaM Unit := withOperands input fun data a _ _ _ =>
  storeU64 data 24 (a % 10)

def mod8Lit (input : Ptr) : SolanaM Unit := withOperands input fun data _ _ s _ =>
  storeU8 data 24 (s % 10)

def mod16Lit (input : Ptr) : SolanaM Unit := withOperands input fun data a _ _ _ =>
  storeU16 data 24 (a.toUInt16 % 10)

def mod32Lit (input : Ptr) : SolanaM Unit := withOperands input fun data a _ _ _ =>
  storeU32 data 24 (a.toUInt32 % 10)

def shr8 (input : Ptr) : SolanaM Unit := withOperands input fun data _ _ s t =>
  storeU8 data 24 (s >>> t)

def shr8Wide (input : Ptr) : SolanaM Unit := withOperands input fun data _ _ s t =>
  storeU64 data 24 (s >>> t).toUInt64

def shr16Wide (input : Ptr) : SolanaM Unit := withOperands input fun data a b _ _ =>
  storeU64 data 24 (a.toUInt16 >>> b.toUInt16).toUInt64

def shr32Wide (input : Ptr) : SolanaM Unit := withOperands input fun data a b _ _ =>
  storeU64 data 24 (a.toUInt32 >>> b.toUInt32).toUInt64

def shr8LitWide (input : Ptr) : SolanaM Unit := withOperands input fun data _ _ s _ =>
  storeU64 data 24 (s >>> 3).toUInt64

def chain (input : Ptr) : SolanaM Unit := withOperands input fun data _ _ s t =>
  storeU64 data 24 (((s + t) / t) % s).toUInt64

end LeanSVM.Verify.NarrowDivTest

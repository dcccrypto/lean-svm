import LeanSVM
import LeanSVM.Compiler.CertifyDriver

/-!
Arithmetic that `Compiler.Meaning` reads back (lean-svm#173): word, `UInt32`, `UInt16` and `UInt8`
operations, comparisons and conversions. `narrowDivEntry` divides below 64 bits (lean-svm#263).
`lean-svm certify ... --kernel-proof` reads these programs back from their lowered code.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.MeaningArithTest

open LeanSVM

/-- Account data: two words and a byte in, five words out. -/
def entry (input : Ptr) : SolanaM Unit := do
  let acc := Input.firstAccount input
  let data := AccountView.dataPtr acc
  let len ← AccountView.dataLen acc
  SolanaM.require (64 ≤ len) Err.invalidAccountData
  let a ← loadU64 data 0
  let b ← loadU64 data 8
  let s ← loadU8 data 16
  SolanaM.require (s ≤ 70) Err.invalidInstructionData
  let c := s.toUInt64
  -- No check on `b` before it divides.
  storeU64 data 24 ((a * b) ||| (a / b) ||| (a % b))
  SolanaM.require (a < b) Err.invalidInstructionData
  storeU64 data 32 ((a <<< c) ||| (b >>> c))
  let x := a.toUInt32
  let y := b.toUInt32
  SolanaM.require (x < y) Err.invalidInstructionData
  storeU64 data 40 ((x * y + x - y).toUInt64)
  storeU64 data 48 (((x <<< y) ||| (x >>> y)).toUInt64 + (s * s + s).toUInt64)
  storeU64 data 56 ((a.toUInt16 * b.toUInt16).toUInt64 + (x ^^^ y).toUInt64)
  pure ()

/-- Quotients and remainders of bytes, `UInt16` and `UInt32`, stored at their width and widened. Nothing
checks a divisor. -/
def narrowDivEntry (input : Ptr) : SolanaM Unit := do
  let acc := Input.firstAccount input
  let data := AccountView.dataPtr acc
  let len ← AccountView.dataLen acc
  SolanaM.require (64 ≤ len) Err.invalidAccountData
  let a ← loadU64 data 0
  let b ← loadU64 data 8
  let s ← loadU8 data 16
  let t ← loadU8 data 17
  storeU8 data 24 (s / t)
  storeU8 data 25 (s % t)
  storeU16 data 26 ((a.toUInt16 / b.toUInt16) ^^^ (a.toUInt16 % b.toUInt16))
  storeU32 data 28 ((a.toUInt32 / b.toUInt32) ^^^ (a.toUInt32 % b.toUInt32))
  storeU64 data 32 ((s / t).toUInt64 + (s % t).toUInt64 + (s >>> t).toUInt64)
  storeU64 data 40 ((a.toUInt16 / b.toUInt16).toUInt64 + (a.toUInt16 % b.toUInt16).toUInt64)
  storeU64 data 48 ((a.toUInt32 / b.toUInt32).toUInt64 + (a.toUInt32 % b.toUInt32).toUInt64)
  storeU64 data 56 (a.toUInt16 >>> b.toUInt16).toUInt64

end LeanSVM.Verify.MeaningArithTest

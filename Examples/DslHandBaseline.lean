/-
  Examples.DslHandBaseline
  Hand-written equivalents of the three DSL demo handlers (`demoDeposit`, `demoTransfer`,
  `demoClose`), with the same guards, guard order, error codes, writes and logs. They are the
  baseline for ELF size and compute units of the `dsl_entry`-compiled DSL entries:
    `LeanSVM.Verify.VerifiedHandlerTest.demoEntry`, `.demoTransferEntry`,
    `LeanSVM.Verify.VerifiedCpiHandlerTest.demoCloseEntry`.
  `svm-runner/tests/dsl_entries.rs` runs every row on both ELFs and compares results.
-/
import LeanSVM

open LeanSVM

namespace Examples.DslHandBaseline

def DEMO_MAGIC : UInt64 := 0x5641554C54303031
def RECEIPT_MAGIC : UInt64 := 0x5245435430303031

open AccountView (isWritable isSigner ownerPtr keyPtr dataPtr dataLen) in
/-- `[vault (w, program-owned, ≥ 16 B, magic at 0), auth (signer)]`: adds `amt` to `vault[8]`. -/
def depositEntry (input : Ptr) : SolanaM Unit := do
  let (vault, auth, ix, pid) ← Input.parseStrict2 input
  SolanaM.require (ix.len >= 8) Err.invalidInstructionData
  SolanaM.require (← isWritable vault) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (ownerPtr vault) pid) Err.illegalOwner
  SolanaM.require ((← dataLen vault) >= 16) Err.invalidAccountData
  SolanaM.require ((← loadU64 (dataPtr vault) 0) == DEMO_MAGIC) Err.invalidAccountData
  SolanaM.require (← isSigner auth) Err.missingRequiredSignature
  SolanaM.require (!(← pubkeyEq (keyPtr vault) (keyPtr auth))) Err.invalidAccountData
  let bal ← loadU64 (dataPtr vault) 8
  let amt ← loadU64 ix.ptr 0
  let newBal ← checkedAdd64 bal amt
  storeU64 (dataPtr vault) 8 newBal
  log64 1 newBal 0 0 0

open AccountView (isWritable isSigner ownerPtr keyPtr dataPtr dataLen) in
/-- One vault spec check, as `AccountSpec.check` runs it for `vault3Spec`. -/
@[inline] def vaultGuard (v : AccountView) (pid : Ptr) : SolanaM Unit := do
  SolanaM.require (← isWritable v) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (ownerPtr v) pid) Err.illegalOwner
  SolanaM.require ((← dataLen v) >= 16) Err.invalidAccountData
  SolanaM.require ((← loadU64 (dataPtr v) 0) == DEMO_MAGIC) Err.invalidAccountData

open AccountView (isSigner keyPtr dataPtr) in
/-- `[from, to (vaults), auth (signer)]`: moves `amt` from `from[8]` to `to[8]`. -/
def transferEntry (input : Ptr) : SolanaM Unit := do
  let (src, dst, auth, ix, pid) ← Input.parseStrict3 input
  SolanaM.require (ix.len >= 8) Err.invalidInstructionData
  vaultGuard src pid
  vaultGuard dst pid
  SolanaM.require (← isSigner auth) Err.missingRequiredSignature
  SolanaM.require (!(← pubkeyEq (keyPtr src) (keyPtr dst))) Err.invalidAccountData
  let fromBal ← loadU64 (dataPtr src) 8
  let toBal ← loadU64 (dataPtr dst) 8
  let amt ← loadU64 ix.ptr 0
  let newFrom ← checkedSub64 fromBal amt
  let newTo ← checkedAdd64 toBal amt
  storeU64 (dataPtr src) 8 newFrom
  storeU64 (dataPtr dst) 8 newTo
  log64 2 newFrom newTo 0 0

open AccountView (isWritable isSigner ownerPtr keyPtr dataPtr dataLen lamports setLamports) in
/-- `[receipt (w, program-owned, ≥ 8 B, magic at 0), dest (w, signer)]`: zeroes the magic and
    moves all receipt lamports to `dest`. -/
def closeEntry (input : Ptr) : SolanaM Unit := do
  let (receipt, dest, _, pid) ← Input.parseStrict2 input
  SolanaM.require (← isWritable receipt) Err.invalidAccountData
  SolanaM.require (← pubkeyEq (ownerPtr receipt) pid) Err.illegalOwner
  SolanaM.require ((← dataLen receipt) >= 8) Err.invalidAccountData
  SolanaM.require ((← loadU64 (dataPtr receipt) 0) == RECEIPT_MAGIC) Err.invalidAccountData
  SolanaM.require (← isWritable dest) Err.invalidAccountData
  SolanaM.require (← isSigner dest) Err.missingRequiredSignature
  SolanaM.require (!(← pubkeyEq (keyPtr receipt) (keyPtr dest))) Err.invalidAccountData
  let lam ← lamports receipt
  let dstLam ← lamports dest
  let total ← checkedAdd64 dstLam lam
  storeU64 (dataPtr receipt) 0 0
  setLamports dest total
  setLamports receipt 0
  log64 99 lam 0 0 0

end Examples.DslHandBaseline

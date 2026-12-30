/-
  Examples.LiveRegions
  Programs that Solana stops since `virtual_address_space_adjustments` (mainnet slot 473,472,000) and that the
  model runs to success. `svm-runner/tests/live_regions.rs` runs them on LiteSVM.
-/
import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.Verify.Harness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Harness

namespace Examples.LiveRegions

/-- Keeps the highest price: one account with one word, instruction data is the new price. -/
def keepHighest (input : Ptr) : SolanaM Unit := do
  let (record, ix, _) ← Input.parseStrict1 input
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  let len ← AccountView.dataLen record
  SolanaM.require (len == 8) Err.invalidAccountData
  let price ← loadU64 ix.ptr 0
  let high ← loadU64 (AccountView.dataPtr record) 0
  storeU64 (AccountView.dataPtr record) 0 (if price > high then price else high)

/-- The control: the same program that stores only a higher price. -/
def storeOnlyHigher (input : Ptr) : SolanaM Unit := do
  let (record, ix, _) ← Input.parseStrict1 input
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  let len ← AccountView.dataLen record
  SolanaM.require (len == 8) Err.invalidAccountData
  let price ← loadU64 ix.ptr 0
  let high ← loadU64 (AccountView.dataPtr record) 0
  if price > high then storeU64 (AccountView.dataPtr record) 0 price

/-- One byte behind the data. -/
def readBehind (input : Ptr) : SolanaM Unit := do
  let (record, _, _) ← Input.parseStrict1 input
  let len ← AccountView.dataLen record
  let _ ← loadU8 (AccountView.dataPtr record + len) 0

def tx (price : UInt64) (writable : Bool) : HarnessTx :=
  { programId := testPubkey 9
    accounts := [{ key := testPubkey 1, owner := testPubkey 9, lamports := 5000000, isWritable := writable,
                   data := bytesOfList (u64LeBytes 100) }]
    ixData := bytesOfList (u64LeBytes price) }

def succeeds (t : HarnessTx) (entry : Ptr → SolanaM Unit) : Bool :=
  (executeAgaveTxnWithStatus t.toChain t.programId entry t.toMetas t.toSigners t.ixData).2

-- A price that is not higher, on a read-only record. The model says success for both programs; Solana refuses
-- `keepHighest` with `ReadonlyDataModified`.
#guard succeeds (tx 50 false) keepHighest
#guard succeeds (tx 50 false) storeOnlyHigher
#guard succeeds (tx 50 true) keepHighest
#guard succeeds (tx 0 false) readBehind

end Examples.LiveRegions

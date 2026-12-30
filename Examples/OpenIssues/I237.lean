import LeanSVM.CPI
import LeanSVM.Verify.Harness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Harness

namespace Examples.GrowAfterCall

/-- Accounts: payer (writable, signer), record (writable, 16 bytes, owned by this program), System. Data: one word. -/
def entrypoint (input : Ptr) : SolanaM Unit := do
  let (payer, record, sys, ix, _) ← Input.parseStrict3 input
  SolanaM.require (ix.len == 8) Err.invalidInstructionData
  AccountView.writeDataU64 record 16 (← loadU64 ix.ptr 0)  -- the new word, behind the 16 bytes
  CPI.systemTransfer sys payer record 1000                 -- a call that gets the record
  storeU64 record ABI.accDataLenOffset 24                  -- data_len := 24

def tx : HarnessTx :=
  { programId := testPubkey 9
    accounts :=
      [{ key := testPubkey 1, lamports := 10000000, isSigner := true, isWritable := true },
       { key := testPubkey 2, owner := testPubkey 9, lamports := 5000000, isWritable := true,
         data := bytesOfList (List.replicate 16 0xaa) },
       { key := Pubkey.zero, lamports := 1, executable := true }]
    ixData := bytesOfList (u64LeBytes 0x1122334455667788) }

/-- Success, and the word is in the record. On chain: success, and the word is 0. -/
example :
    let (c, ok) := executeAgaveTxnWithStatus tx.toChain tx.programId entrypoint tx.toMetas tx.toSigners tx.ixData
    (ok, byteArrayReadU64 (c.acctOrEmpty (testPubkey 2)).data 16) = (true, 0x1122334455667788) := by
  decide +kernel

end Examples.GrowAfterCall

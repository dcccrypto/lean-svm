import LeanSVM

/-! Small entrypoints that compare one call each with Solana (`svm-runner/tests/calls_verify.rs`). -/

open LeanSVM

namespace Examples.CallsVerify

/-- Does nothing: a called program. -/
def noop (_ : Ptr) : SolanaM Unit := pure ()

@[inline] private def meta_ (metaPtr : Ptr) (acc : AccountView) (writable signer : UInt8) : SolanaM Unit := do
  storeU64 metaPtr 0 (AccountView.keyPtr acc)
  storeU8 metaPtr 8 writable
  storeU8 metaPtr 9 signer

/-- Accounts `[callee, a, b, c]`. Data: `[n, then 3 × (account 0..2, writable, signer), then the call's data]`.
The call gets the first `n` metas and the infos of `a`, `b`, `c`. -/
def relay (input : Ptr) : SolanaM Unit := do
  let (prog, a, b, c, ix, _) ← Input.parse4 input
  SolanaM.require (ix.len >= 10) Err.invalidInstructionData
  let n ← loadU8 ix.ptr 0
  SolanaM.require (n <= 3) Err.invalidInstructionData
  let buf ← stackAlloc 384
  let metas := buf + 40
  let infos := buf + 96
  let i0 ← loadU8 ix.ptr 1
  let w0 ← loadU8 ix.ptr 2
  let s0 ← loadU8 ix.ptr 3
  meta_ metas (if i0 == 0 then a else if i0 == 1 then b else c) w0 s0
  let i1 ← loadU8 ix.ptr 4
  let w1 ← loadU8 ix.ptr 5
  let s1 ← loadU8 ix.ptr 6
  meta_ (metas + 16) (if i1 == 0 then a else if i1 == 1 then b else c) w1 s1
  let i2 ← loadU8 ix.ptr 7
  let w2 ← loadU8 ix.ptr 8
  let s2 ← loadU8 ix.ptr 9
  meta_ (metas + 32) (if i2 == 0 then a else if i2 == 1 then b else c) w2 s2
  CPI.writeAccountInfo infos a
  CPI.writeAccountInfo (infos + 56) b
  CPI.writeAccountInfo (infos + 112) c
  CPI.writeInstruction buf (AccountView.keyPtr prog) metas n.toUInt64 (ix.ptr + 10) (ix.len - 10)
  let rc ← sysInvokeSignedC buf infos 3 0 0
  SolanaM.require (rc == 0) rc

/-- Accounts `[callee, ro]`. Writes `data[0]` into the read-only `ro`, calls with no accounts, writes 0 back. -/
def roRestore (input : Ptr) : SolanaM Unit := do
  let (prog, ro, ix, _) ← Input.parse2 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let dirty ← loadU8 ix.ptr 0
  let buf ← stackAlloc 64
  storeU8 (AccountView.dataPtr ro) 0 dirty
  CPI.writeInstruction buf (AccountView.keyPtr prog) (buf + 40) 0 (buf + 48) 0
  let rc ← sysInvokeSignedC buf (buf + 56) 0 0 0
  SolanaM.require (rc == 0) rc
  storeU8 (AccountView.dataPtr ro) 0 0

/-- Accounts `[callee, x, store]`; one read-only meta and one info, both for `x`. Data `[mode]`:
0 = info on the stack, 1 = the same with `data_len + 10241`, 2 = info in the data of `store`. -/
def infoProbe (input : Ptr) : SolanaM Unit := do
  let (prog, x, store, ix, _) ← Input.parse3 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let mode ← loadU8 ix.ptr 0
  let buf ← stackAlloc 160
  let metas := buf + 40
  let data := buf + 56
  meta_ metas x 0 0
  CPI.writeInstruction buf (AccountView.keyPtr prog) metas 1 data 0
  if mode == 2 then do
    let infos := AccountView.dataPtr store
    CPI.writeAccountInfo infos x
    let rc ← sysInvokeSignedC buf infos 1 0 0
    SolanaM.require (rc == 0) rc
  else do
    let infos := buf + 72
    CPI.writeAccountInfo infos x
    if mode == 1 then storeU64 infos 16 ((← AccountView.dataLen x) + 10241)
    let rc ← sysInvokeSignedC buf infos 1 0 0
    SolanaM.require (rc == 0) rc

end Examples.CallsVerify

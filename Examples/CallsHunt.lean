/-
  Examples.CallsHunt
  Minimal ordinary Lean programs exercising lean-svm#267 call-model boundaries
  (I01-I20) against LiteSVM 0.18.2 / Agave 4.3.2.
-/
import LeanSVM

open LeanSVM

namespace Examples.CallsHunt

/-- Raw `SolAccountMeta` writer WITHOUT `CPI.requireNotProgram` so we can test `sysInvokeSignedC`
    directly on writable executable accounts and non-boolean meta flags. -/
@[always_inline, inline] private def rawWriteMeta (metaPtr : Ptr) (acc : AccountView)
    (writable signer : UInt8) : SolanaM Unit := do
  storeU64 metaPtr 0 (AccountView.keyPtr acc)
  storeU8  metaPtr 8 writable
  storeU8  metaPtr 9 signer

@[always_inline, inline] private def pickAcc (idx : UInt8) (a0 a1 a2 a3 prog : AccountView) : AccountView :=
  if idx == 0 then a0
  else if idx == 1 then a1
  else if idx == 2 then a2
  else if idx == 3 then a3
  else prog

/-- Flexible 5-account unsigned CPI caller: accounts `[progToCall, a0, a1, a2, a3]`.
    `mode == 0` uses `rawWriteMeta`; `mode == 9` uses `CPI.writeMeta` (with `requireNotProgram`). -/
def flexCpi (input : Ptr) : SolanaM Unit := do
  let (prog, a0, a1, a2, a3, ix, _) ← Input.parse5 input
  SolanaM.require (ix.len >= 20) Err.invalidInstructionData
  let numMetas := (← loadU8 ix.ptr 0) &&& 7
  let numInfos := (← loadU8 ix.ptr 1) &&& 7
  let mode     ← loadU8 ix.ptr 18
  let buf ← stackAlloc 640
  let metas := buf + 40
  let infos := buf + 160
  let m0Acc := pickAcc (← loadU8 ix.ptr 2) a0 a1 a2 a3 prog
  let m0W   ← loadU8 ix.ptr 3
  let m0S   ← loadU8 ix.ptr 4
  let m1Acc := pickAcc (← loadU8 ix.ptr 5) a0 a1 a2 a3 prog
  let m1W   ← loadU8 ix.ptr 6
  let m1S   ← loadU8 ix.ptr 7
  let m2Acc := pickAcc (← loadU8 ix.ptr 8) a0 a1 a2 a3 prog
  let m2W   ← loadU8 ix.ptr 9
  let m2S   ← loadU8 ix.ptr 10
  let m3Acc := pickAcc (← loadU8 ix.ptr 11) a0 a1 a2 a3 prog
  let m3W   ← loadU8 ix.ptr 12
  let m3S   ← loadU8 ix.ptr 13
  if mode == 9 then
    if numMetas >= 1 then CPI.writeMeta metas m0Acc m0W m0S
    if numMetas >= 2 then CPI.writeMeta (metas + 16) m1Acc m1W m1S
    if numMetas >= 3 then CPI.writeMeta (metas + 32) m2Acc m2W m2S
    if numMetas >= 4 then CPI.writeMeta (metas + 48) m3Acc m3W m3S
  else
    rawWriteMeta metas m0Acc m0W m0S
    rawWriteMeta (metas + 16) m1Acc m1W m1S
    rawWriteMeta (metas + 32) m2Acc m2W m2S
    rawWriteMeta (metas + 48) m3Acc m3W m3S
  CPI.writeAccountInfo infos a0
  CPI.writeAccountInfo (infos + 56) a1
  CPI.writeAccountInfo (infos + 112) a2
  CPI.writeAccountInfo (infos + 168) a3
  CPI.writeAccountInfo (infos + 224) a0
  CPI.writeAccountInfo (infos + 280) a0
  CPI.writeAccountInfo (infos + 336) a0
  let cpiDataPtr := ix.ptr + 20
  let cpiDataLen := ix.len - 20
  CPI.writeInstruction buf (AccountView.keyPtr prog) metas numMetas.toUInt64 cpiDataPtr cpiDataLen
  let rc ← sysInvokeSignedC buf infos numInfos.toUInt64 0 0
  SolanaM.require (rc == 0) rc

/-- I03b/I03c tampered `SolAccountInfo` CPI caller (same `ix` layout as `flexCpi`).
    `mode == 1`: `infos[0].dataLen = a0.dataLen + 10241`
    `mode == 3`: `infos[0].dataPtr = prog.keyPtr` (wrong non-stack buffer) -/
def tamperCpi (input : Ptr) : SolanaM Unit := do
  let (prog, a0, _, _, _, ix, _) ← Input.parse5 input
  SolanaM.require (ix.len >= 20) Err.invalidInstructionData
  let m0W  ← loadU8 ix.ptr 3
  let m0S  ← loadU8 ix.ptr 4
  let mode ← loadU8 ix.ptr 18
  let buf ← stackAlloc 160
  let metas := buf + 40
  let infos := buf + 64
  rawWriteMeta metas a0 m0W m0S
  let origLen ← AccountView.dataLen a0
  let isSig ← rawLoadU8 (a0 + ABI.accIsSignerOffset)
  let isWrt ← rawLoadU8 (a0 + ABI.accIsWritableOffset)
  let isExe ← rawLoadU8 (a0 + ABI.accIsExecutableOffset)
  CPI.writeInstruction buf (AccountView.keyPtr prog) metas 1 (ix.ptr + 20) (ix.len - 20)
  let rc ←
    if mode == 1 then do
      storeU64 infos 0 (AccountView.keyPtr a0)
      storeU64 infos 8 (a0 + ABI.accLamportsOffset)
      storeU64 infos 16 (origLen + 10241)
      storeU64 infos 24 (AccountView.dataPtr a0)
      storeU64 infos 32 (AccountView.ownerPtr a0)
      storeU64 infos 40 0
      storeU8  infos 48 isSig
      storeU8  infos 49 isWrt
      storeU8  infos 50 isExe
      sysInvokeSignedC buf infos 1 0 0
    else do
      storeU64 infos 0 (AccountView.keyPtr a0)
      storeU64 infos 8 (a0 + ABI.accLamportsOffset)
      storeU64 infos 16 origLen
      storeU64 infos 24 (AccountView.keyPtr prog)
      storeU64 infos 32 (AccountView.ownerPtr a0)
      storeU64 infos 40 0
      storeU8  infos 48 isSig
      storeU8  infos 49 isWrt
      storeU8  infos 50 isExe
      sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc

/-- I10 PDA signer seed edge-case CPI caller (same `ix` layout as `flexCpi`).
    `mode == 5`: 1-seed `[0x42, bump]` signing for `a0`
    `mode == 6`: 0-seed unused signer
    `mode == 7`: 17-seed unused signer
    `mode == 8`: 33-byte unused seed -/
def pdaCpi (input : Ptr) : SolanaM Unit := do
  let (prog, a0, _, _, _, ix, _) ← Input.parse5 input
  SolanaM.require (ix.len >= 20) Err.invalidInstructionData
  let mode ← loadU8 ix.ptr 18
  let bump ← loadU8 ix.ptr 19
  let buf ← stackAlloc 640
  let metas := buf + 40
  let infos := buf + 64
  let seedBuf := buf + 128
  let seedsArr := buf + 192
  let signersArr := buf + 480
  rawWriteMeta metas a0 0 1
  CPI.writeAccountInfo infos a0
  let cpiDataPtr := ix.ptr + 20
  let cpiDataLen := ix.len - 20
  let rc ←
    if mode == 5 then do
      CPI.writeInstruction buf (AccountView.keyPtr prog) metas 1 cpiDataPtr cpiDataLen
      storeU8 seedBuf 0 0x42
      storeU8 seedBuf 1 bump
      storeU64 seedsArr 0 seedBuf
      storeU64 seedsArr 8 2
      storeU64 signersArr 0 seedsArr
      storeU64 signersArr 8 1
      sysInvokeSignedC buf infos 1 signersArr 1
    else if mode == 6 then do
      CPI.writeInstruction buf (AccountView.keyPtr prog) metas 0 cpiDataPtr cpiDataLen
      storeU64 signersArr 0 0
      storeU64 signersArr 8 0
      sysInvokeSignedC buf infos 0 signersArr 1
    else if mode == 7 then do
      CPI.writeInstruction buf (AccountView.keyPtr prog) metas 0 cpiDataPtr cpiDataLen
      storeU64 signersArr 0 seedsArr
      storeU64 signersArr 8 17
      sysInvokeSignedC buf infos 0 signersArr 1
    else do
      CPI.writeInstruction buf (AccountView.keyPtr prog) metas 0 cpiDataPtr cpiDataLen
      storeU64 seedsArr 0 seedBuf
      storeU64 seedsArr 8 33
      storeU64 signersArr 0 seedsArr
      storeU64 signersArr 8 1
      sysInvokeSignedC buf infos 0 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Inspecting / mutating callee for I03, I04, I05, I06, I08, I09.
    `ix[0]` selects behavior:
      0: return 24 bytes: [a0.isSigner, a0.isWritable, a0.isExecutable, a1.dupMarker,
         0,0,0,0, a0.dataLen(u64), a0.lamports(u64)] (works with >= 1 account; if 1 acc, dupMarker=0xEE)
      1: shrink a0 to 4 bytes (leaving bytes 4..16 dirty with 0xBB at off 12)
      2: close a0 into a1 (a1.lamports += a0.lamports, a0.lamports = 0, a0.dataLen = 0, a0.owner = 0)
      3: grow a0 to 16 bytes and write 0xBB at off 12
      4: grow a0 by 6000 bytes
      5: change a0.owner to a1.key
      6: write 0xCC to a0.data[0]
      7: setReturnData `[0xDE, 0xAD, 0xBE, 0xEF]`
      8: getReturnData into stack and return `[len_lo, byte0]`
      9: idle (no-op) -/
def inspectCallee (input : Ptr) : SolanaM Unit := do
  let n ← Input.numAccounts input
  let after ← Input.skipAccounts (Input.firstAccount input) n
  let ix ← Input.instructionDataAt after
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let mode ← loadU8 ix.ptr 0
  if mode == 9 then
    pure ()
  else if mode == 7 then
    let out ← stackAlloc 8
    storeU8 out 0 0xDE
    storeU8 out 1 0xAD
    storeU8 out 2 0xBE
    storeU8 out 3 0xEF
    setReturnData out 4
  else if mode == 8 then
    let buf ← stackAlloc 64
    let pidBuf := buf + 16
    let out := buf + 48
    let got ← getReturnData buf 16 pidBuf
    storeU8 out 0 got.toUInt8
    storeU8 out 1 (← loadU8 buf 0)
    setReturnData out 2
  else
    SolanaM.require (n >= 1) Err.notEnoughAccountKeys
    let a0 := Input.firstAccount input
    if mode == 0 then
      let out ← stackAlloc 32
      storeU8 out 0 (← rawLoadU8 (a0 + ABI.accIsSignerOffset))
      storeU8 out 1 (← rawLoadU8 (a0 + ABI.accIsWritableOffset))
      storeU8 out 2 (← rawLoadU8 (a0 + ABI.accIsExecutableOffset))
      if n >= 2 then
        let a1 ← AccountView.nextCursor a0
        storeU8 out 3 (← rawLoadU8 a1)
      else
        storeU8 out 3 0xEE
      storeU64 out 8 (← AccountView.dataLen a0)
      storeU64 out 16 (← AccountView.lamports a0)
      setReturnData out 24
    else if mode == 1 then
      storeU8 (AccountView.dataPtr a0) 12 0xBB
      rawStoreU64 (a0 + ABI.accDataLenOffset) 4
    else if mode == 2 then
      SolanaM.require (n >= 2) Err.notEnoughAccountKeys
      let a1 ← AccountView.nextCursor a0
      let lam0 ← AccountView.lamports a0
      let lam1 ← AccountView.lamports a1
      AccountView.setLamports a0 0
      AccountView.setLamports a1 (lam1 + lam0)
      rawStoreU64 (a0 + ABI.accDataLenOffset) 0
      rawStoreU64 (a0 + ABI.accOwnerOffset) 0
      rawStoreU64 (a0 + ABI.accOwnerOffset + 8) 0
      rawStoreU64 (a0 + ABI.accOwnerOffset + 16) 0
      rawStoreU64 (a0 + ABI.accOwnerOffset + 24) 0
    else if mode == 3 then
      rawStoreU64 (a0 + ABI.accDataLenOffset) 16
      storeU8 (AccountView.dataPtr a0) 12 0xBB
    else if mode == 4 then
      let len ← AccountView.dataLen a0
      rawStoreU64 (a0 + ABI.accDataLenOffset) (len + 6000)
    else if mode == 5 then
      SolanaM.require (n >= 2) Err.notEnoughAccountKeys
      let a1 ← AccountView.nextCursor a0
      pubkeyCopy (AccountView.ownerPtr a0) (AccountView.keyPtr a1)
    else if mode == 6 then
      storeU8 (AccountView.dataPtr a0) 0 0xCC
    else
      SolanaM.require false Err.invalidInstructionData

/-- I05a: call `inspectCallee(1)` (shrink a0 from 16 to 4 leaving 0xBB at 12), then return `[a0.dataLen_lo, a0.data[12]]`. -/
def shrinkAndRead (input : Ptr) : SolanaM Unit := do
  let (a0, callee, _, _) ← Input.parse2 input
  let buf ← stackAlloc 160
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 120
  storeU8 data 0 1
  rawWriteMeta metas a0 1 0
  CPI.writeAccountInfo infos a0
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 1 data 1
  let rc ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc == 0) rc
  let out := buf + 128
  let len ← AccountView.dataLen a0
  let b12 ← loadU8 (AccountView.dataPtr a0) 12
  storeU8 out 0 len.toUInt8
  storeU8 out 1 b12
  setReturnData out 2

/-- I05b: call `inspectCallee(2)` to close a0 into a1 (signer), then revive a0 via System::Transfer(1M) + Allocate(16).
    Accounts: `a0 (W,S, owned by callee), a1 (W,S, System), system, callee`. -/
def closeAndRevive (input : Ptr) : SolanaM Unit := do
  let (a0, a1, sys, callee, _, _) ← Input.parse4 input
  let buf ← stackAlloc 256
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 192
  -- 1. Close a0 into a1
  storeU8 data 0 2
  rawWriteMeta metas a0 1 0
  rawWriteMeta (metas + 16) a1 1 0
  CPI.writeAccountInfo infos a0
  CPI.writeAccountInfo (infos + 56) a1
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 2 data 1
  let rc1 ← sysInvokeSignedC buf infos 2 0 0
  SolanaM.require (rc1 == 0) rc1
  -- 2. Revive a0: System::Transfer(a1 -> a0, 1_000_000)
  storeU32 data 0 2
  storeU64 data 4 1000000
  rawWriteMeta metas a1 1 1
  rawWriteMeta (metas + 16) a0 1 0
  CPI.writeAccountInfo infos a1
  CPI.writeAccountInfo (infos + 56) a0
  CPI.writeInstruction buf (AccountView.keyPtr sys) metas 2 data 12
  let rc2 ← sysInvokeSignedC buf infos 2 0 0
  SolanaM.require (rc2 == 0) rc2
  -- 3. System::Allocate(a0, 16)
  storeU32 data 0 8
  storeU64 data 4 16
  rawWriteMeta metas a0 1 1
  CPI.writeAccountInfo infos a0
  CPI.writeInstruction buf (AccountView.keyPtr sys) metas 1 data 12
  let rc3 ← sysInvokeSignedC buf infos 1 0 0
  SolanaM.require (rc3 == 0) rc3
  let out := buf + 224
  storeU64 out 0 (← AccountView.dataLen a0)
  setReturnData out 8

/-- I06 callee: `ix[0] == 0` -> grow a0 by 6000; `ix[0] == 1` -> self-CPI `ix[0]=0` (grow +6000 -> 12008), then shrink back to 6008.
    Accounts: `[a0 (W), selfProg]`. -/
def nestedGrowCallee (input : Ptr) : SolanaM Unit := do
  let (a0, selfProg, ix, _) ← Input.parse2 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let mode ← loadU8 ix.ptr 0
  if mode == 0 then
    let len ← AccountView.dataLen a0
    rawStoreU64 (a0 + ABI.accDataLenOffset) (len + 6000)
  else
    let buf ← stackAlloc 256
    let metas := buf + 40
    let infos := buf + 72
    let data  := buf + 192
    storeU8 data 0 0
    rawWriteMeta metas a0 1 0
    rawWriteMeta (metas + 16) selfProg 0 0
    CPI.writeAccountInfo infos a0
    CPI.writeAccountInfo (infos + 56) selfProg
    CPI.writeInstruction buf (AccountView.keyPtr selfProg) metas 2 data 1
    let rc ← sysInvokeSignedC buf infos 2 0 0
    SolanaM.require (rc == 0) rc
    -- Shrink back to 6008 so outer caller's `cpiGrowthOk` passes in model!
    rawStoreU64 (a0 + ABI.accDataLenOffset) 6008

/-- I06 caller: calls `nestedGrowCallee(0)` (+6000 -> 6008), then calls `nestedGrowCallee(1)` (self-CPI +6000 -> 12008, shrink -> 6008). -/
def nestedGrowCaller (input : Ptr) : SolanaM Unit := do
  let (a0, callee, _, _) ← Input.parse2 input
  let buf ← stackAlloc 256
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 192
  -- First call: mode 0
  storeU8 data 0 0
  rawWriteMeta metas a0 1 0
  rawWriteMeta (metas + 16) callee 0 0
  CPI.writeAccountInfo infos a0
  CPI.writeAccountInfo (infos + 56) callee
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 2 data 1
  let rc1 ← sysInvokeSignedC buf infos 2 0 0
  SolanaM.require (rc1 == 0) rc1
  -- Second call: mode 1 (re-write AccountInfo so dataLen = 6008!)
  storeU8 data 0 1
  CPI.writeAccountInfo infos a0
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 2 data 1
  let rc2 ← sysInvokeSignedC buf infos 2 0 0
  SolanaM.require (rc2 == 0) rc2

/-- I07a: credit unpassed foreign account `aForeign` by +1000 (from `aOwn`), call `idle` with 0 accounts,
    then move 500 back from `aForeign` to `aOwn` (net +500 to `aForeign`).
    Accounts: `aOwn (W, owned by caller), aForeign (W, owned by System), callee`. -/
def unpassedLamports (input : Ptr) : SolanaM Unit := do
  let (aOwn, aForeign, callee, _, _) ← Input.parse3 input
  let lOwn ← AccountView.lamports aOwn
  let lFor ← AccountView.lamports aForeign
  AccountView.setLamports aOwn (lOwn - 1000)
  AccountView.setLamports aForeign (lFor + 1000)
  let buf ← stackAlloc 128
  let data := buf + 64
  storeU8 data 0 9 -- idle
  CPI.writeInstruction buf (AccountView.keyPtr callee) 0 0 data 1
  let rc ← sysInvokeSignedC buf 0 0 0 0
  SolanaM.require (rc == 0) rc
  AccountView.setLamports aOwn (lOwn - 500)
  AccountView.setLamports aForeign (lFor + 500)

/-- I07b: temporarily dirty unpassed read-only account `aRo.data[0] = 0xFF`, call `idle` with 0 accounts,
    then restore `aRo.data[0] = 0x00`. Accounts: `aRo (RO), callee`. -/
def unpassedRoDirty (input : Ptr) : SolanaM Unit := do
  let (aRo, callee, _, _) ← Input.parse2 input
  let old ← loadU8 (AccountView.dataPtr aRo) 0
  storeU8 (AccountView.dataPtr aRo) 0 0xFF
  let buf ← stackAlloc 128
  let data := buf + 64
  storeU8 data 0 9 -- idle
  CPI.writeInstruction buf (AccountView.keyPtr callee) 0 0 data 1
  let rc ← sysInvokeSignedC buf 0 0 0 0
  SolanaM.require (rc == 0) rc
  storeU8 (AccountView.dataPtr aRo) 0 old

/-- I08a: callee hands `a0` to caller (`mode=5`), then caller writes `0xAA` and grows `a0` to 16 bytes.
    Accounts: `a0 (W, owned by callee, 8B zero), callerProg (RO), callee (RO)`. -/
def ownerHandover (input : Ptr) : SolanaM Unit := do
  let (a0, callerProg, callee, _, _) ← Input.parse3 input
  let buf ← stackAlloc 256
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 192
  storeU8 data 0 5
  rawWriteMeta metas a0 1 0
  rawWriteMeta (metas + 16) callerProg 0 0
  CPI.writeAccountInfo infos a0
  CPI.writeAccountInfo (infos + 56) callerProg
  CPI.writeInstruction buf (AccountView.keyPtr callee) metas 2 data 1
  let rc ← sysInvokeSignedC buf infos 2 0 0
  SolanaM.require (rc == 0) rc
  rawStoreU64 (a0 + ABI.accDataLenOffset) 16
  storeU8 (AccountView.dataPtr a0) 0 0xAA
  storeU8 (AccountView.dataPtr a0) 12 0xDD

/-- I09a/b: return data across calls.
    `ix[0] == 0`: setReturnData `[1,2]`, call `inspectCallee(9)` (idle), call getReturnData, return `[got_lo]`.
    `ix[0] == 1`: call `inspectCallee(7)` (sets `DEADBEEF`), call `inspectCallee(9)` (idle), return `[got_lo]`.
    `ix[0] == 2`: call `inspectCallee(7)` (sets `DEADBEEF`) and return WITHOUT calling setReturnData (middle relay).
    `ix[0] == 3`: call `mid` with `ix=[2]`, then call getReturnData and return `[got_lo, byte0]`.
    Accounts: `[callee, mid]`. -/
def retDataChain (input : Ptr) : SolanaM Unit := do
  let (callee, mid, ix, _) ← Input.parse2 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let mode ← loadU8 ix.ptr 0
  let buf ← stackAlloc 256
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 192
  let rdBuf := buf + 200
  let pidBuf := buf + 216
  if mode == 0 then
    storeU8 data 0 0x11
    setReturnData data 1
    storeU8 data 0 9
    CPI.writeInstruction buf (AccountView.keyPtr callee) 0 0 data 1
    let rc ← sysInvokeSignedC buf 0 0 0 0
    SolanaM.require (rc == 0) rc
    let got ← getReturnData rdBuf 16 pidBuf
    storeU8 data 0 got.toUInt8
    setReturnData data 1
  else if mode == 1 then
    storeU8 data 0 7
    CPI.writeInstruction buf (AccountView.keyPtr callee) 0 0 data 1
    let rc1 ← sysInvokeSignedC buf 0 0 0 0
    SolanaM.require (rc1 == 0) rc1
    storeU8 data 0 9
    CPI.writeInstruction buf (AccountView.keyPtr callee) 0 0 data 1
    let rc2 ← sysInvokeSignedC buf 0 0 0 0
    SolanaM.require (rc2 == 0) rc2
    let got ← getReturnData rdBuf 16 pidBuf
    storeU8 data 0 got.toUInt8
    setReturnData data 1
  else if mode == 2 then
    storeU8 data 0 7
    CPI.writeInstruction buf (AccountView.keyPtr callee) 0 0 data 1
    let rc ← sysInvokeSignedC buf 0 0 0 0
    SolanaM.require (rc == 0) rc
  else
    storeU8 data 0 2
    rawWriteMeta metas callee 0 0
    rawWriteMeta (metas + 16) mid 0 0
    CPI.writeAccountInfo infos callee
    CPI.writeAccountInfo (infos + 56) mid
    CPI.writeInstruction buf (AccountView.keyPtr mid) metas 2 data 1
    let rc ← sysInvokeSignedC buf infos 2 0 0
    SolanaM.require (rc == 0) rc
    let got ← getReturnData rdBuf 16 pidBuf
    storeU8 data 0 got.toUInt8
    storeU8 data 1 (← loadU8 rdBuf 0)
    setReturnData data 2

/-- I09c: `sol_get_return_data` with overlapping `dataOutPtr == programIdOutPtr`. -/
def retDataOverlap (input : Ptr) : SolanaM Unit := do
  let (_, _) ← Input.parse0 input
  let buf ← stackAlloc 64
  storeU8 buf 0 0x42
  setReturnData buf 4
  let got ← getReturnData buf 4 buf
  SolanaM.require (got == 4) Err.invalidInstructionData

/-- I09d: `sol_try_find_program_address` with overlapping `bumpPtr == addressPtr + 16`. -/
def pdaOverlap (input : Ptr) : SolanaM Unit := do
  let (_, progId) ← Input.parse0 input
  let buf ← stackAlloc 64
  let rc ← tryFindProgramAddress 0 0 progId buf (buf + 16)
  SolanaM.require (rc == 0) rc

/-- I14: self-CPI depth relay. `ix[0]` = remaining CPI hops (`3` => depth 4, `4` => depth 5).
    Accounts: `[selfProg]`. -/
def depthRelay (input : Ptr) : SolanaM Unit := do
  let (selfProg, ix, _) ← Input.parse1 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let rem ← loadU8 ix.ptr 0
  if rem == 0 then
    pure ()
  else
    let buf ← stackAlloc 160
    let metas := buf + 40
    let infos := buf + 56
    let data  := buf + 120
    storeU8 data 0 (rem - 1)
    rawWriteMeta metas selfProg 0 0
    CPI.writeAccountInfo infos selfProg
    CPI.writeInstruction buf (AccountView.keyPtr selfProg) metas 1 data 1
    let rc ← sysInvokeSignedC buf infos 1 0 0
    SolanaM.require (rc == 0) rc

@[always_inline, inline] private def write4Infos (dst : Ptr) (acc : AccountView) : SolanaM Unit := do
  CPI.writeAccountInfo dst acc
  CPI.writeAccountInfo (dst + 56) acc
  CPI.writeAccountInfo (dst + 112) acc
  CPI.writeAccountInfo (dst + 168) acc

@[noinline] private def write16Infos (dst : Ptr) (acc : AccountView) : SolanaM Unit := do
  write4Infos dst acc
  write4Infos (dst + 224) acc
  write4Infos (dst + 448) acc
  write4Infos (dst + 672) acc

/-- I15a: CPI with `0` metas and `ix[0]` infos (<= 129) stored in `scratch` account data.
    Accounts: `[callee, scratch (W, 8192B)]`. -/
def manyInfosCpi (input : Ptr) : SolanaM Unit := do
  let (callee, scratch, ix, _) ← Input.parse2 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let cnt ← loadU8 ix.ptr 0
  let buf ← stackAlloc 64
  let infos := AccountView.dataPtr scratch
  write16Infos infos callee
  write16Infos (infos + 896) callee
  write16Infos (infos + 1792) callee
  write16Infos (infos + 2688) callee
  write16Infos (infos + 3584) callee
  write16Infos (infos + 4480) callee
  write16Infos (infos + 5376) callee
  write16Infos (infos + 6272) callee
  CPI.writeAccountInfo (infos + 7168) callee
  let data  := buf + 48
  storeU8 data 0 9 -- idle
  CPI.writeInstruction buf (AccountView.keyPtr callee) 0 0 data 1
  let rc ← sysInvokeSignedC buf infos cnt.toUInt64 0 0
  SolanaM.require (rc == 0) rc

/-- I17: caller owns `a0` (len 8), sets `info.dataLen = 16` (leaving slot len 8), self-CPIs (`ix=[1]`)
    which writes `0xBB` at `a0.data[12]` without changing length, then outer reads `[slot_len_lo, data[12]]`.
    Accounts: `[a0 (W, owned by self), selfProg]`. -/
def infoResizeSelf (input : Ptr) : SolanaM Unit := do
  let (a0, selfProg, ix, _) ← Input.parse2 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let mode ← loadU8 ix.ptr 0
  if mode == 1 then
    storeU8 (AccountView.dataPtr a0) 12 0xBB
  else
    let buf ← stackAlloc 256
    let metas := buf + 40
    let infos := buf + 72
    let data  := buf + 192
    storeU8 data 0 1
    rawWriteMeta metas a0 1 0
    rawWriteMeta (metas + 16) selfProg 0 0
    CPI.writeAccountInfo infos a0
    CPI.writeAccountInfo (infos + 56) selfProg
    storeU64 infos 16 16 -- info.dataLen = 16 while slot len = 8!
    CPI.writeInstruction buf (AccountView.keyPtr selfProg) metas 2 data 1
    let rc ← sysInvokeSignedC buf infos 2 0 0
    SolanaM.require (rc == 0) rc
    let out := buf + 200
    storeU8 out 0 (← AccountView.dataLen a0).toUInt8
    storeU8 out 1 (← loadU8 (AccountView.dataPtr a0) 12)
    setReturnData out 2

/-- I15a-stack: CPI with `0` metas and `ix[0]` infos (<= 129) stored in a stack buffer (`stackAlloc`).
    Accounts: `[callee]`. -/
def manyInfosStack (input : Ptr) : SolanaM Unit := do
  let (callee, ix, _) ← Input.parse1 input
  SolanaM.require (ix.len >= 1) Err.invalidInstructionData
  let cnt ← loadU8 ix.ptr 0
  let buf ← stackAlloc 64
  let infos ← stackAlloc 14336
  write16Infos infos callee
  write16Infos (infos + 896) callee
  write16Infos (infos + 1792) callee
  write16Infos (infos + 2688) callee
  write16Infos (infos + 3584) callee
  write16Infos (infos + 4480) callee
  write16Infos (infos + 5376) callee
  write16Infos (infos + 6272) callee
  CPI.writeAccountInfo (infos + 7168) callee
  let data := buf + 48
  storeU8 data 0 9 -- idle
  CPI.writeInstruction buf (AccountView.keyPtr callee) 0 0 data 1
  let rc ← sysInvokeSignedC buf infos cnt.toUInt64 0 0
  SolanaM.require (rc == 0) rc

/-- I01-bump: calls `System::Transfer(src -> prog_b, 1000)` where `prog_b` is writable executable,
    then bumps `prog_b.lamports += 1000` in caller's own input buffer to match `TransactionContext`.
    Accounts: `[system, src (W,S), prog_b (W, exec)]`. -/
def sysTransferToExecBump (input : Ptr) : SolanaM Unit := do
  let (sys, src, progB, _, _) ← Input.parse3 input
  let buf ← stackAlloc 256
  let metas := buf + 40
  let infos := buf + 72
  let data  := buf + 192
  storeU32 data 0 2
  storeU64 data 4 1000
  rawWriteMeta metas src 1 1
  rawWriteMeta (metas + 16) progB 1 0
  CPI.writeAccountInfo infos src
  CPI.writeAccountInfo (infos + 56) progB
  CPI.writeInstruction buf (AccountView.keyPtr sys) metas 2 data 12
  let rc ← sysInvokeSignedC buf infos 2 0 0
  SolanaM.require (rc == 0) rc
  let lp ← AccountView.lamports progB
  AccountView.setLamports progB (lp + 1000)

/-- F1 PoC: calls SPL Token `Transfer(src[RO], src[RO], auth[S], 100)` and returns `[0xDE, 0xAD]`
    if the CPI succeeds. Model (`defaultCpiHandler`) proves `[0xDE, 0xAD]` is unreachable;
    Solana mainnet (`p-token@v1.0.0`) accepts and returns `[0xDE, 0xAD]`!
    Accounts: `[token, src (RO), auth (RO, S)]`. -/
def roTokenBypass (input : Ptr) : SolanaM Unit := do
  let (tok, src, auth, _, _) ← Input.parse3 input
  let buf ← stackAlloc 320
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  storeU8  data 0 3
  storeU64 data 1 100
  CPI.writeMeta metas src 0 0
  CPI.writeMeta (metas + 16) src 0 0
  CPI.writeMeta (metas + 32) auth 0 1
  CPI.writeAccountInfo infos src
  CPI.writeAccountInfo (infos + 56) auth
  CPI.writeInstruction buf (AccountView.keyPtr tok) metas 3 data 9
  let rc ← sysInvokeSignedC buf infos 2 0 0
  SolanaM.require (rc == 0) rc
  let out := buf + 272
  storeU8 out 0 0xDE
  storeU8 out 1 0xAD
  setReturnData out 2

end Examples.CallsHunt

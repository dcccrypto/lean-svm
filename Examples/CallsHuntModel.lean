/-
  Examples.CallsHuntModel
  Evaluates the Lean runtime model (`HarnessTx`, `serializeAgaveTx`, `EndAccepted`,
  `defaultCpiHandler`, `calleeLinkedCpiHandler`, `TokenKept`) on I01-I20 and prints every verdict.
  Run with: `lake env lean --run Examples/CallsHuntModel.lean`
-/
import Examples.CallsHunt
import LeanSVM.Verify.CalleeLink
import LeanSVM.Verify.EndAccepted
import LeanSVM.Verify.Harness
import LeanSVM.Verify.TokenRule

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.Harness
open Examples.CallsHunt

namespace Examples.CallsHuntModel

private def progA : Pubkey := testPubkey 9
private def progB : Pubkey := testPubkey 8
private def progC : Pubkey := testPubkey 7
private def pk1   : Pubkey := testPubkey 1
private def pk2   : Pubkey := testPubkey 2
private def pk3   : Pubkey := testPubkey 3
private def pk4   : Pubkey := testPubkey 4

private def mkIx (nM nI : UInt8) (ms : List (UInt8 × UInt8 × UInt8))
    (is : List UInt8) (mode bump : UInt8) (cpiData : List UInt8) : ByteArray :=
  let mAt (k : Nat) : List UInt8 :=
    match ms[k]? with | some (i, w, s) => [i, w, s] | none => [0, 0, 0]
  let iAt (k : Nat) : UInt8 := is[k]?.getD 0
  bytesOfList ([nM, nI] ++ mAt 0 ++ mAt 1 ++ mAt 2 ++ mAt 3 ++
    [iAt 0, iAt 1, iAt 2, iAt 3, mode, bump] ++ cpiData)

private def splMintData (auth : Pubkey) (supply : UInt64 := 1000) (dec : UInt8 := 6) : ByteArray :=
  bytesOfList (u32LeBytes 1 ++ pubkeyToBytes auth ++ u64LeBytes supply ++ [dec, 1] ++ List.replicate 36 0)

private def splTokenData (mint owner : Pubkey) (amount : UInt64)
    (state : UInt8 := 1) (del : Option (Pubkey × UInt64) := none)
    (nativeReserve : Option UInt64 := none) (closeAuth : Option Pubkey := none) : ByteArray :=
  let delOpt := match del with | some _ => u32LeBytes 1 | none => u32LeBytes 0
  let delKey := match del with | some (k, _) => pubkeyToBytes k | none => List.replicate 32 0
  let delAmt := match del with | some (_, a) => u64LeBytes a | none => u64LeBytes 0
  let natOpt := match nativeReserve with | some _ => u32LeBytes 1 | none => u32LeBytes 0
  let natVal := match nativeReserve with | some r => u64LeBytes r | none => u64LeBytes 0
  let clsOpt := match closeAuth with | some _ => u32LeBytes 1 | none => u32LeBytes 0
  let clsKey := match closeAuth with | some k => pubkeyToBytes k | none => List.replicate 32 0
  bytesOfList (pubkeyToBytes mint ++ pubkeyToBytes owner ++ u64LeBytes amount ++
    delOpt ++ delKey ++ [state] ++ natOpt ++ natVal ++ delAmt ++ clsOpt ++ clsKey)

private def fmtStep (r : SvmStep Unit) : String :=
  match r with
  | .ok () s => s!"OK ret={s.returnData}"
  | .err c _ => s!"ERR({c})"

private def showCase (name : String) (tx : HarnessTx) (entry : Ptr → SolanaM Unit)
    (checkAgave : Bool := false) : IO Unit := do
  let r := tx.run entry
  if checkAgave then
    let sAg0 := { serializeAgaveTx tx.toChain tx.toMetas tx.toSigners tx.ixData tx.programId with
      cpiHandler := tx.cpiHandler }
    let slots := agaveSlotSpecs tx.toChain tx.toMetas tx.toSigners
    let ag := match entry ACC_MEM_LO sAg0 with
      | .ok () sPost => agavePostCheck sAg0 sPost tx.programId slots
      | .err _ _ => false
    IO.println s!"MODEL {name}: step={fmtStep r} agave={ag}"
  else
    IO.println s!"MODEL {name}: step={fmtStep r}"
  (← IO.getStdout).flush

private def writeBytes (m : UInt64 → UInt8) (p : Ptr) : List UInt8 → (UInt64 → UInt8)
  | [] => m
  | b :: bs => writeBytes (memWriteU8 m p b) (p + 1) bs

private def agreeH : VerifyCpiHandler := fun m _ => (0, m)

private def linkedInspect (pid : Pubkey) (fb : VerifyCpiHandler := defaultCpiHandler) : VerifyCpiHandler :=
  calleeLinkedCpiHandler pid (do inspectCallee ACC_MEM_LO; pure 0) fb

def runAll : IO Unit := do
  -- I01: Writable program account credited via System::Transfer & UnwrapLamports
  let txSys : HarnessTx := {
    programId := progA
    accounts := [
      { key := systemProgId, executable := true },
      { key := pk1, owner := systemProgId, lamports := 2000000, isSigner := true, isWritable := true },
      { key := progB, owner := progC, lamports := 1000000, executable := true, isWritable := true },
      { key := pk3 }, { key := pk4 }
    ]
    ixData := mkIx 2 2 [(0,1,1),(1,1,0)] [0,1] 0 0 (u32LeBytes 2 ++ u64LeBytes 1000)
  }
  showCase "I01_sys_transfer_to_exec_raw" txSys flexCpi
  showCase "I01_sys_transfer_to_exec_sdk" { txSys with ixData := mkIx 2 2 [(0,1,1),(1,1,0)] [0,1] 9 0 (u32LeBytes 2 ++ u64LeBytes 1000) } flexCpi
  let wsol := splTokenData nativeMintPubkey pk3 500000 1 none (some 754475)
  let txUnwrap : HarnessTx := {
    programId := progA
    accounts := [
      { key := splTokenProgId, executable := true },
      { key := pk1, owner := splTokenProgId, lamports := 1254475, data := wsol, isWritable := true },
      { key := progB, owner := progC, lamports := 1000000, executable := true, isWritable := true },
      { key := pk3, isSigner := true }, { key := pk4 }
    ]
    ixData := mkIx 3 3 [(0,1,0),(1,1,0),(2,0,1)] [0,1,2] 0 0 ([45, 1] ++ u64LeBytes 1000)
  }
  showCase "I01_unwrap_to_exec_raw" txUnwrap flexCpi

  -- I02: Running program / System / Clock / SPL Token passed writable at top-level and forwarded writable
  let clockKey : Pubkey := ⟨0x06a7d51718c774c9, 0x28566398691d5eb6, 0x8b5eb8a39b4b6d5c, 0x73555b6000000000⟩
  for (tag, target) in [("I02_self_prog_writable_cpi", progA), ("I02_system_writable_cpi", systemProgId), ("I02_clock_writable_cpi", clockKey), ("I02_token_writable_cpi", splTokenProgId)] do
    let txW : HarnessTx := {
      programId := progA
      accounts := [
        { key := progB, executable := true },
        { key := target, executable := true, isWritable := true },
        { key := pk2 }, { key := pk3 }, { key := pk4 }
      ]
      ixData := mkIx 1 0 [(0,1,0)] [] 0 0 [0]
      cpiHandler := agreeH
    }
    showCase tag txW flexCpi

  -- I03: Executable account as data: missing info, oversized info, bogus ptrs, writable exec
  let baseExec (mode : UInt8) (nI : UInt8) (w : UInt8) : HarnessTx := {
    programId := progA
    accounts := [
      { key := progB, executable := true },
      { key := progC, owner := progB, lamports := 500000, data := bytesOfList [1,2,3,4], executable := true, isWritable := (w == 1) },
      { key := pk2 }, { key := pk3 }, { key := pk4 }
    ]
    ixData := mkIx 1 nI [(0,w,0)] [0] mode 0 [0]
    cpiHandler := agreeH
  }
  showCase "I03a_exec_no_info" (baseExec 0 0 0) flexCpi
  showCase "I03b_exec_oversized_info" (baseExec 1 1 0) tamperCpi
  showCase "I03c_exec_bogus_dataPtr" (baseExec 3 1 0) tamperCpi
  showCase "I03d_exec_writable_inspect" (baseExec 0 0 1) flexCpi

  -- I04: Same account twice with different rights
  let txDup (w0 w1 : UInt8) (mode : UInt8) : HarnessTx := {
    programId := progA
    accounts := [
      { key := progB, executable := true },
      { key := pk1, owner := progB, lamports := 1000000, data := bytesOfList (List.replicate 8 0), isWritable := true },
      { key := pk2 }, { key := pk3 }, { key := pk4 }
    ]
    ixData := mkIx 2 1 [(0,w0,0),(0,w1,0)] [0] 0 0 [mode]
    cpiHandler := agreeH
  }
  showCase "I04a_dup_RO_RW_inspect" (txDup 0 1 0) flexCpi
  showCase "I04b_dup_RO_RW_mutate" (txDup 0 1 6) flexCpi
  showCase "I04c_dup_RW_RO_inspect" (txDup 1 0 0) flexCpi
  let srcD := splTokenData pk4 pk3 1000
  let dstD := splTokenData pk4 pk3 0
  let txSplDup : HarnessTx := {
    programId := progA
    accounts := [
      { key := splTokenProgId, executable := true },
      { key := pk1, owner := splTokenProgId, lamports := 1000000, data := srcD, isWritable := true },
      { key := pk2, owner := splTokenProgId, lamports := 1000000, data := dstD, isWritable := true },
      { key := pk3, isSigner := true }, { key := pk4 }
    ]
    ixData := mkIx 4 3 [(0,0,0),(1,1,0),(2,0,1),(0,1,0)] [0,1,2] 0 0 ([3] ++ u64LeBytes 100)
  }
  showCase "I04d_spl_src_RO_then_RW" txSplDup flexCpi
  showCase "I04e_spl_auth_nonS_then_S" { txSplDup with ixData := mkIx 4 3 [(0,1,0),(1,1,0),(2,0,0),(2,0,1)] [0,1,2] 0 0 ([3] ++ u64LeBytes 100) } flexCpi

  -- I05: Shrink and read; Close and revive
  let txShrink : HarnessTx := {
    programId := progA
    accounts := [
      { key := pk1, owner := progB, lamports := 1000000, data := bytesOfList (List.replicate 16 0xAA), isWritable := true },
      { key := progB, executable := true }
    ]
    cpiHandler := linkedInspect progB
  }
  showCase "I05a_shrink_and_read" txShrink shrinkAndRead
  let closeH : VerifyCpiHandler := fun mem inv =>
    if memReadBytes mem inv.progKeyPtr 32 == pubkeyToBytes progB then
      match inv.infos with
      | a0 :: a1 :: _ =>
        let l0 := memReadU64 mem a0.lamportsPtr
        let l1 := memReadU64 mem a1.lamportsPtr
        let m1 := memWriteU64 mem a1.lamportsPtr (l1 + l0)
        let m2 := memWriteU64 m1 a0.lamportsPtr 0
        let m3 := memWriteU64 m2 (a0.infoPtr + 16) 0
        let m3b := memWriteU64 m3 (a0.lamportsPtr + 8) 0
        let m4 := writeBytes m3b a0.ownerPtr (List.replicate 32 0)
        (0, m4)
      | _ => (1, mem)
    else defaultCpiHandler mem inv
  let txClose : HarnessTx := {
    programId := progA
    accounts := [
      { key := pk1, owner := progB, lamports := 1000000, data := bytesOfList (List.replicate 8 0), isSigner := true, isWritable := true },
      { key := pk2, owner := systemProgId, lamports := 2000000, isSigner := true, isWritable := true },
      { key := systemProgId, executable := true },
      { key := progB, executable := true }
    ]
    cpiHandler := closeH
  }
  showCase "I05b_close_and_revive" txClose closeAndRevive

  -- I06: Nested CPI 10 KiB growth cap bypass in CalleeLink (instant direct check)
  let tx2 : HarnessTx := {
    programId := progA
    accounts := [
      { key := pk1, owner := progB, lamports := 1000000, data := bytesOfList (List.replicate 8 0), isWritable := true },
      { key := progB, executable := true }
    ]
  }
  let sP := tx2.build.1
  let p0 := accPtrAt tx2 0
  let p1 := accPtrAt tx2 1
  let info0 : CpiAccountInfo :=
    { infoPtr := 0x200000100, keyPtr := p0 + 8, lamportsPtr := p0 + 72, dataLen := 6008,
      dataPtr := p0 + 88, ownerPtr := p0 + 40, isSigner := false, isWritable := true }
  let m0 := memWriteU64 sP.mem 0x200000200 (p0 + 8)
  let m1 := memWriteU8 m0 0x200000208 1
  let inv6 : CpiInvocation :=
    { progKeyPtr := p1 + 8, metasPtr := 0x200000200, metasLen := 1, dataPtr := 0x200000300, dataLen := 0,
      infos := [info0], seedsPtr := 0, seedsLen := 0,
      callerProgramId := pubkeyToBytes progA, callerSlotPrivileges := sP.callerSlotPrivileges,
      callerSlots := sP.callerSlots }
  match marshalCpiCalleeState progB m1 inv6 with
  | none => IO.println "MODEL I06_nested_growth_12008_shrink_6008: marshal=none"
  | some csQ =>
    let qOrigLen := csQ.callerSlots.head?.map (·.info.dataLen)
    let innerInv : CpiInvocation := { inv6 with callerSlots := csQ.callerSlots }
    let innerInfo : CpiAccountInfo := match csQ.callerSlots.head? with | some s => s.info | none => info0
    let ok12008 := cpiGrowthOk innerInv innerInfo 12008
    let okAtP := cpiGrowthOk inv6 info0 6008
    IO.println s!"MODEL I06_nested_growth_12008_shrink_6008: qCallerSlotsOrigLen={qOrigLen} innerGrow12008_ok={ok12008} outerReturn6008_ok={okAtP}"
  (← IO.getStdout).flush

  -- I07: Unpassed foreign lamports / unpassed RO dirty across unrelated CPI
  let txLam : HarnessTx := {
    programId := progA
    accounts := [
      { key := pk1, owner := progA, lamports := 2000000, isWritable := true },
      { key := pk2, owner := systemProgId, lamports := 1000000, isWritable := true },
      { key := progB, executable := true }
    ]
    cpiHandler := agreeH
  }
  showCase "I07a_unpassed_lamports_credit_then_reduce" txLam unpassedLamports true
  let txRo : HarnessTx := {
    programId := progA
    accounts := [
      { key := pk1, owner := systemProgId, lamports := 1000000, data := bytesOfList (List.replicate 8 0), isWritable := false },
      { key := progB, executable := true }
    ]
    cpiHandler := agreeH
  }
  showCase "I07b_unpassed_ro_dirty_restored" txRo unpassedRoDirty true

  -- I08: Owner changed in callee to caller, then caller writes & grows
  let handoverH : VerifyCpiHandler := fun mem inv =>
    if memReadBytes mem inv.progKeyPtr 32 == pubkeyToBytes progB then
      match inv.infos with
      | a0 :: a1 :: _ =>
        let k1 := memReadBytes mem a1.keyPtr 32
        (0, writeBytes mem a0.ownerPtr k1)
      | _ => (1, mem)
    else defaultCpiHandler mem inv
  let txOwn : HarnessTx := {
    programId := progA
    accounts := [
      { key := pk1, owner := progB, lamports := 1000000, data := bytesOfList (List.replicate 8 0), isWritable := true },
      { key := progA, executable := true },
      { key := progB, executable := true }
    ]
    cpiHandler := handoverH
  }
  showCase "I08_owner_handover_to_caller" txOwn ownerHandover true

  -- I09: Return data across calls + overlapping output buffers
  let txRet (m : UInt8) : HarnessTx := {
    programId := progA
    accounts := [{ key := progB, executable := true }, { key := progC, executable := true }]
    ixData := bytesOfList [m]
    cpiHandler := linkedInspect progB
  }
  showCase "I09a_own_ret_cleared_by_cpi" (txRet 0) retDataChain
  showCase "I09b_old_cpi_ret_cleared_by_new_cpi" (txRet 1) retDataChain
  showCase "I09c_get_return_data_overlap" { programId := progA } retDataOverlap
  showCase "I09d_pda_overlap" { programId := progA } pdaOverlap

  -- I10: Signer seeds
  let txSeed (mode : UInt8) : HarnessTx := {
    programId := progA
    accounts := [{ key := progB, executable := true }, { key := pk1 }, { key := pk2 }, { key := pk3 }, { key := pk4 }]
    ixData := mkIx 0 0 [] [] mode 0 [9]
    cpiHandler := agreeH
  }
  showCase "I10_unused_0seeds" (txSeed 6) pdaCpi
  showCase "I10_unused_17seeds" (txSeed 7) pdaCpi
  showCase "I10_unused_33byte_seed" (txSeed 8) pdaCpi

  -- I11: Token ops with a PROGRAM (executable) account as authority
  let srcP := splTokenData pk4 progB 1000
  let dstP := splTokenData pk4 pk1 0
  let mintP := splMintData progB 1000 6
  let wsolP := splTokenData nativeMintPubkey progB 100000 1 none (some 754475)
  let txXfer (nI : UInt8) : HarnessTx := {
    programId := progA
    accounts := [
      { key := splTokenProgId, executable := true },
      { key := pk1, owner := splTokenProgId, lamports := 1000000, data := srcP, isWritable := true },
      { key := pk2, owner := splTokenProgId, lamports := 1000000, data := dstP, isWritable := true },
      { key := progB, executable := true, isSigner := true },
      { key := pk4, owner := splTokenProgId, lamports := 1000000, data := mintP }
    ]
    ixData := mkIx 3 nI [(0,1,0),(1,1,0),(2,0,1)] [0,1,2] 0 0 ([3] ++ u64LeBytes 100)
  }
  showCase "I11_transfer_exec_auth_with_info" (txXfer 3) flexCpi
  showCase "I11_transfer_exec_auth_no_info" (txXfer 2) flexCpi
  showCase "I11_mintto_exec_auth" {
    programId := progA
    accounts := [
      { key := splTokenProgId, executable := true },
      { key := pk4, owner := splTokenProgId, lamports := 1000000, data := mintP, isWritable := true },
      { key := pk2, owner := splTokenProgId, lamports := 1000000, data := dstP, isWritable := true },
      { key := progB, executable := true, isSigner := true }, { key := pk1 }
    ]
    ixData := mkIx 3 3 [(0,1,0),(1,1,0),(2,0,1)] [0,1,2] 0 0 ([7] ++ u64LeBytes 100)
  } flexCpi
  showCase "I11_burn_exec_auth" {
    programId := progA
    accounts := [
      { key := splTokenProgId, executable := true },
      { key := pk1, owner := splTokenProgId, lamports := 1000000, data := srcP, isWritable := true },
      { key := pk4, owner := splTokenProgId, lamports := 1000000, data := mintP, isWritable := true },
      { key := progB, executable := true, isSigner := true }, { key := pk2 }
    ]
    ixData := mkIx 3 3 [(0,1,0),(1,1,0),(2,0,1)] [0,1,2] 0 0 ([8] ++ u64LeBytes 100)
  } flexCpi
  showCase "I11_unwrap_exec_auth" {
    programId := progA
    accounts := [
      { key := splTokenProgId, executable := true },
      { key := pk1, owner := splTokenProgId, lamports := 854475, data := wsolP, isWritable := true },
      { key := pk2, owner := systemProgId, lamports := 1000000, isWritable := true },
      { key := progB, executable := true, isSigner := true }, { key := pk4 }
    ]
    ixData := mkIx 3 3 [(0,1,0),(1,1,0),(2,0,1)] [0,1,2] 0 0 ([45, 1] ++ u64LeBytes 100)
  } flexCpi

  -- I12: p-token / System READ-ONLY accounts on zero-amount / self-transfer / no-op (CLASS B!)
  let mintD := splMintData pk3 1000 6
  let mkTokTx (w0 w1 : Bool) (ms : List (UInt8 × UInt8 × UInt8)) (cpiD : List UInt8) : HarnessTx := {
    programId := progA
    accounts := [
      { key := splTokenProgId, executable := true },
      { key := pk1, owner := splTokenProgId, lamports := 1000000, data := srcD, isWritable := w0 },
      { key := pk2, owner := splTokenProgId, lamports := 1000000, data := dstD, isWritable := w1 },
      { key := pk3, isSigner := true },
      { key := pk4, owner := splTokenProgId, lamports := 1000000, data := mintD, isWritable := w1 }
    ]
    ixData := mkIx ms.length.toUInt8 4 ms [0,1,2,3] 0 0 cpiD
  }
  showCase "I12a_spl_transfer_0_RO" (mkTokTx false false [(0,0,0),(1,0,0),(2,0,1)] ([3] ++ u64LeBytes 0)) flexCpi
  showCase "I12b_spl_transferChecked_0_RO" (mkTokTx false false [(0,0,0),(3,0,0),(1,0,0),(2,0,1)] ([12] ++ u64LeBytes 0 ++ [6])) flexCpi
  showCase "I12c_spl_transfer_self_100_RO" (mkTokTx false false [(0,0,0),(0,0,0),(2,0,1)] ([3] ++ u64LeBytes 100)) flexCpi
  showCase "I12h_spl_transferChecked_self_100_RO" (mkTokTx false false [(0,0,0),(3,0,0),(0,0,0),(2,0,1)] ([12] ++ u64LeBytes 100 ++ [6])) flexCpi
  showCase "I12d_spl_mintto_0_RO" (mkTokTx false false [(3,0,0),(1,0,0),(2,0,1)] ([7] ++ u64LeBytes 0)) flexCpi
  showCase "I12e_spl_burn_0_RO" (mkTokTx false false [(0,0,0),(3,0,0),(2,0,1)] ([8] ++ u64LeBytes 0)) flexCpi
  showCase "I12f_spl_setAuth_same_RO" (mkTokTx false false [(0,0,0),(2,0,1)] ([6, 2, 1] ++ pubkeyToBytes pk3)) flexCpi
  showCase "I12i_spl_unwrap_0_RO" {
    programId := progA
    accounts := [
      { key := splTokenProgId, executable := true },
      { key := pk1, owner := splTokenProgId, lamports := 854475, data := splTokenData nativeMintPubkey pk3 100000 1 none (some 754475), isWritable := false },
      { key := pk2, owner := systemProgId, lamports := 1000000, isWritable := false },
      { key := pk3, isSigner := true }, { key := pk4 }
    ]
    ixData := mkIx 3 3 [(0,0,0),(1,0,0),(2,0,1)] [0,1,2] 0 0 ([45, 1] ++ u64LeBytes 0)
  } flexCpi
  showCase "I12g_sys_transfer_0_RO_nonempty_nonSys" {
    programId := progA
    accounts := [
      { key := systemProgId, executable := true },
      { key := pk1, owner := progA, lamports := 1000000, data := bytesOfList [1,2,3,4], isSigner := true, isWritable := false },
      { key := pk2, owner := systemProgId, lamports := 1000000, isWritable := false },
      { key := pk3 }, { key := pk4 }
    ]
    ixData := mkIx 2 2 [(0,0,1),(1,0,0)] [0,1] 0 0 (u32LeBytes 2 ++ u64LeBytes 0)
  } flexCpi

  -- I13: Frozen, delegate, close auth, SetAuthority trailing, UnwrapLamports src==dst
  let frozenD := splTokenData pk4 pk3 1000 2
  let frozenWsol := splTokenData nativeMintPubkey pk3 100000 2 none (some 754475)
  let state3Wsol := splTokenData nativeMintPubkey pk3 100000 3 none (some 754475)
  let delEqOwnD := splTokenData pk4 pk3 1000 1 (some (pk3, 10))
  let delZeroD  := splTokenData pk4 pk3 1000 1 (some (pk2, 0))
  let mkSingle (d0 : ByteArray) (cpiD : List UInt8) (ms : List (UInt8 × UInt8 × UInt8) := [(0,1,0),(2,0,1)]) : HarnessTx := {
    programId := progA
    accounts := [
      { key := splTokenProgId, executable := true },
      { key := pk1, owner := splTokenProgId, lamports := 854475, data := d0, isWritable := true },
      { key := pk2, owner := splTokenProgId, lamports := 1000000, data := splTokenData pk4 pk3 0, isWritable := true, isSigner := true },
      { key := pk3, isSigner := true },
      { key := pk4, owner := splTokenProgId, lamports := 1000000, data := mintD, isWritable := true }
    ]
    ixData := mkIx ms.length.toUInt8 4 ms [0,1,2,3] 0 0 cpiD
  }
  showCase "I13a_setAuth_close_frozen" (mkSingle frozenD ([6, 3, 1] ++ pubkeyToBytes pk2)) flexCpi
  showCase "I13a_setAuth_owner_frozen" (mkSingle frozenD ([6, 2, 1] ++ pubkeyToBytes pk2)) flexCpi
  showCase "I13a_unwrap_frozen_state2" (mkSingle frozenWsol ([45, 1] ++ u64LeBytes 100) [(0,1,0),(1,1,0),(2,0,1)]) flexCpi
  showCase "I13a_unwrap_state3" (mkSingle state3Wsol ([45, 1] ++ u64LeBytes 100) [(0,1,0),(1,1,0),(2,0,1)]) flexCpi
  showCase "I13b_delegate_eq_owner_over_delAmt" (mkSingle delEqOwnD ([3] ++ u64LeBytes 50) [(0,1,0),(1,1,0),(2,0,1)]) flexCpi
  showCase "I13b_delegate_self_xfer_over_delAmt" (mkSingle delEqOwnD ([3] ++ u64LeBytes 50) [(0,1,0),(0,1,0),(2,0,1)]) flexCpi
  showCase "I13b_delegate_amt0_delAmt0" (mkSingle delZeroD ([3] ++ u64LeBytes 0) [(0,1,0),(1,1,0),(1,0,1)]) flexCpi
  showCase "I13c_setAuth_trailing_byte_none" (mkSingle srcD [6, 3, 0, 0xFF]) flexCpi
  showCase "I13c_setAuth_trailing_byte_some" (mkSingle srcD ([6, 3, 1] ++ pubkeyToBytes pk2 ++ [0xFF])) flexCpi
  let wsolNormal := splTokenData nativeMintPubkey pk3 100000 1 none (some 754475)
  showCase "I13d_unwrap_self_100" (mkSingle wsolNormal ([45, 1] ++ u64LeBytes 100) [(0,1,0),(0,1,0),(2,0,1)]) flexCpi
  showCase "I13d_unwrap_empty_normal_10" {
    programId := progA
    accounts := [
      { key := splTokenProgId, executable := true },
      { key := pk1, owner := splTokenProgId, lamports := 854475, data := wsolNormal, isWritable := true },
      { key := pk2, owner := systemProgId, lamports := 0, isWritable := true },
      { key := pk3, isSigner := true }, { key := pk4 }
    ]
    ixData := mkIx 3 3 [(0,1,0),(1,1,0),(2,0,1)] [0,1,2] 0 0 ([45, 1] ++ u64LeBytes 10)
  } flexCpi
  showCase "I13f_unwrap_below_reserve" {
    programId := progA
    accounts := [
      { key := splTokenProgId, executable := true },
      { key := pk1, owner := splTokenProgId, lamports := 754525, data := wsolNormal, isWritable := true },
      { key := pk2, owner := systemProgId, lamports := 1000000, isWritable := true },
      { key := pk3, isSigner := true }, { key := pk4 }
    ]
    ixData := mkIx 3 3 [(0,1,0),(1,1,0),(2,0,1)] [0,1,2] 0 0 ([45, 1] ++ u64LeBytes 100)
  } flexCpi

  -- I14: Depth limit (model has no call-depth bound in sysInvokeSignedC / CalleeLink)
  IO.println "MODEL I14_depth: no_depth_limit_in_sysInvokeSignedC_or_CalleeLink"
  (← IO.getStdout).flush

  -- I15: infosLen 128 vs 129 (direct sysInvokeSignedC guard check) & meta flag = 2
  let sInf : SvmState := { mem := fun _ => 0, cpiHandler := fun m _ => (0, m) }
  let r128 := match sysInvokeSignedC 0x200000100 0x200000200 128 0 0 sInf with | .ok 0 _ => "OK" | _ => "ERR"
  let r129 := match sysInvokeSignedC 0x200000100 0x200000200 129 0 0 sInf with | .ok 0 _ => "OK" | _ => "ERR"
  let r255 := match sysInvokeSignedC 0x200000100 0x200000200 255 0 0 sInf with | .ok 0 _ => "OK" | _ => "ERR"
  let r256 := match sysInvokeSignedC 0x200000100 0x200000200 256 0 0 sInf with | .ok 0 _ => "OK" | _ => "ERR"
  IO.println s!"MODEL I15a_infos_limit: 128={r128} 129={r129} 255={r255} 256={r256}"
  showCase "I15b_meta_writable_2" {
    programId := progA
    accounts := [
      { key := progB, executable := true },
      { key := pk1, owner := progB, lamports := 1000000, isWritable := true },
      { key := pk2 }, { key := pk3 }, { key := pk4 }
    ]
    ixData := mkIx 1 1 [(0,2,0)] [0] 0 0 [9]
    cpiHandler := agreeH
  } flexCpi

  -- I17: infoResizeSelf
  let selfH : VerifyCpiHandler := fun mem inv =>
    if memReadBytes mem inv.progKeyPtr 32 == pubkeyToBytes progA then
      match inv.infos with
      | a0 :: _ => (0, memWriteU8 mem (a0.dataPtr + 12) 0xBB)
      | _ => (1, mem)
    else defaultCpiHandler mem inv
  showCase "I17_info_resize_self" {
    programId := progA
    accounts := [
      { key := pk1, owner := progA, lamports := 1000000, data := bytesOfList (List.replicate 8 0), isWritable := true },
      { key := progA, executable := true }
    ]
    ixData := bytesOfList [0]
    cpiHandler := selfH
  } infoResizeSelf

  -- I18 / I19 / I20
  let dirtyHead := bytesOfList (List.replicate 64 0xFF ++ List.replicate 101 0)
  let dirtyTail := bytesOfList (List.replicate 70 0 ++ [0xAA] ++ List.replicate 94 0)
  showCase "I18_initAcc3_dirty_0_64" {
    programId := progA
    accounts := [
      { key := splTokenProgId, executable := true },
      { key := pk1, owner := splTokenProgId, lamports := 754475, data := dirtyHead, isWritable := true },
      { key := pk2, owner := splTokenProgId, lamports := 1000000, data := mintD },
      { key := pk3 }, { key := pk4 }
    ]
    ixData := mkIx 2 2 [(0,1,0),(1,0,0)] [0,1] 0 0 ([18] ++ pubkeyToBytes pk3)
  } flexCpi
  showCase "I18b_initAcc3_dirty_64_165" {
    programId := progA
    accounts := [
      { key := splTokenProgId, executable := true },
      { key := pk1, owner := splTokenProgId, lamports := 754475, data := dirtyTail, isWritable := true },
      { key := pk2, owner := splTokenProgId, lamports := 1000000, data := mintD },
      { key := pk3 }, { key := pk4 }
    ]
    ixData := mkIx 2 2 [(0,1,0),(1,0,0)] [0,1] 0 0 ([18] ++ pubkeyToBytes pk3)
  } flexCpi
  let txTrail (cpiD : List UInt8) (ms : List (UInt8 × UInt8 × UInt8)) : HarnessTx := {
    programId := progA
    accounts := [
      { key := splTokenProgId, executable := true },
      { key := pk1, owner := splTokenProgId, lamports := 1000000, data := srcD, isWritable := true },
      { key := pk2, owner := splTokenProgId, lamports := 1000000, data := dstD, isWritable := true },
      { key := pk3, isSigner := true },
      { key := pk4, owner := splTokenProgId, lamports := 1000000, data := mintD, isWritable := true }
    ]
    ixData := mkIx ms.length.toUInt8 4 ms [0,1,2,3] 0 0 cpiD
  }
  showCase "I19_transfer_trailing" (txTrail ([3] ++ u64LeBytes 10 ++ [0xFF]) [(0,1,0),(1,1,0),(2,0,1)]) flexCpi
  showCase "I19_transferChecked_trailing" (txTrail ([12] ++ u64LeBytes 10 ++ [6, 0xFF]) [(0,1,0),(3,0,0),(1,1,0),(2,0,1)]) flexCpi
  showCase "I19_mintto_trailing" (txTrail ([7] ++ u64LeBytes 10 ++ [0xFF]) [(3,1,0),(1,1,0),(2,0,1)]) flexCpi
  showCase "I19_burn_trailing" (txTrail ([8] ++ u64LeBytes 10 ++ [0x00]) [(0,1,0),(3,1,0),(2,0,1)]) flexCpi
  showCase "I19_unwrap_none_trailing" (mkSingle wsolNormal [45, 0, 0xFF] [(0,1,0),(1,1,0),(2,0,1)]) flexCpi
  showCase "I19_unwrap_some_trailing" (mkSingle wsolNormal ([45, 1] ++ u64LeBytes 10 ++ [0xFF]) [(0,1,0),(1,1,0),(2,0,1)]) flexCpi
  showCase "I19_initAcc3_trailing" {
    programId := progA
    accounts := [
      { key := splTokenProgId, executable := true },
      { key := pk1, owner := splTokenProgId, lamports := 754475, data := bytesOfList (List.replicate 165 0), isWritable := true },
      { key := pk2, owner := splTokenProgId, lamports := 1000000, data := mintD },
      { key := pk3 }, { key := pk4 }
    ]
    ixData := mkIx 2 2 [(0,1,0),(1,0,0)] [0,1] 0 0 ([18] ++ pubkeyToBytes pk3 ++ [0xFF])
  } flexCpi
  showCase "I20a_sys_allocate_0_RO" {
    programId := progA
    accounts := [
      { key := systemProgId, executable := true },
      { key := pk1, owner := systemProgId, lamports := 1000000, isSigner := true, isWritable := false },
      { key := pk2 }, { key := pk3 }, { key := pk4 }
    ]
    ixData := mkIx 1 1 [(0,0,1)] [0] 0 0 (u32LeBytes 8 ++ u64LeBytes 0)
  } flexCpi
  showCase "I20b_sys_transfer_trailing" {
    programId := progA
    accounts := [
      { key := systemProgId, executable := true },
      { key := pk1, owner := systemProgId, lamports := 1000000, isSigner := true, isWritable := true },
      { key := pk2, owner := systemProgId, lamports := 1000000, isWritable := true },
      { key := pk3 }, { key := pk4 }
    ]
    ixData := mkIx 2 2 [(0,1,1),(1,1,0)] [0,1] 0 0 (u32LeBytes 2 ++ u64LeBytes 10 ++ [0xFF])
  } flexCpi
  showCase "I20c_sys_assign_same_RO_nonSigner" {
    programId := progA
    accounts := [
      { key := systemProgId, executable := true },
      { key := pk1, owner := progA, lamports := 1000000, data := bytesOfList [1,2,3,4], isSigner := false, isWritable := false },
      { key := pk2 }, { key := pk3 }, { key := pk4 }
    ]
    ixData := mkIx 1 1 [(0,0,0)] [0] 0 0 (u32LeBytes 1 ++ pubkeyToBytes progA)
  } flexCpi
  showCase "I20d_sys_transfer_self_100_RO" {
    programId := progA
    accounts := [
      { key := systemProgId, executable := true },
      { key := pk1, owner := systemProgId, lamports := 1000000, isSigner := true, isWritable := false },
      { key := pk2 }, { key := pk3 }, { key := pk4 }
    ]
    ixData := mkIx 2 1 [(0,0,1),(0,0,0)] [0] 0 0 (u32LeBytes 2 ++ u64LeBytes 100)
  } flexCpi
  showCase "I01_sys_transfer_to_exec_bump" {
    programId := progA
    accounts := [
      { key := systemProgId, executable := true },
      { key := pk1, owner := systemProgId, lamports := 2000000, isSigner := true, isWritable := true },
      { key := progB, owner := progC, lamports := 1000000, executable := true, isWritable := true }
    ]
  } sysTransferToExecBump
  showCase "F1_poc_roTokenBypass" {
    programId := progA
    accounts := [
      { key := splTokenProgId, executable := true },
      { key := pk1, owner := splTokenProgId, lamports := 1000000, data := srcD, isWritable := false },
      { key := pk3, isSigner := true }
    ]
  } roTokenBypass

end Examples.CallsHuntModel

def main : IO Unit := Examples.CallsHuntModel.runAll

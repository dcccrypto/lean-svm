import LeanSVM.Compiler.StrictElfDischarge
import LeanSVM.Compiler.StrictElfDischargeCursor
/-! Stage 2D vs `hostSafe`: the new accepted case (a syscall output buffer that overlaps a sibling's spill range)
    is exactly the case in which `SyscallArgsSafe` (the `hostSafe` field of `FullReplayCertificate`) is FALSE:
    `sol_memset_` requires `∀ addr, priv addr → ¬ MemsetWrites ...` with `priv = frameSpillPrivate` = union of ALL
    reachable frames' spill slots, siblings included. Program = Toly's own `syscallInitProg` (SpillReachability.lean ~2902). -/
set_option autoImplicit false
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.SpillReachability LeanSVM.Compiler.SpillTransfer
open LeanSVM.Compiler.RuntimeFrameSafety LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramBlockRefinement
open LeanSVM.Compiler.RuntimeHostSafety LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.ProgramMachine
namespace HostPriv

abbrev privOf (x : Input) : Ptr → Prop :=
  frameSpillPrivate syscallInitProg syscallInitFrameCert syscallInitEntryCert syscallInitHelperCerts x.initStackSp

theorem priv_mem (x : Input) :
    privOf x (x.initStackSp + 4096 + LeanSVM.Compiler.Proofs.signExt16 (-8)) := by
  have hB : syscallInitHelperCerts[1]'(by unfold syscallInitHelperCerts; decide) ∈
      nodeCerts syscallInitEntryCert syscallInitHelperCerts syscallInitProg 2 := by
    show _ ∈ (syscallInitHelperCerts.filter fun hc => hc.func.name == siblingSpillB.name)
    exact List.mem_filter.mpr ⟨List.getElem_mem _, by decide⟩
  refine ⟨1, syscallInitHelperCerts[1]'(by unfold syscallInitHelperCerts; decide), 2,
    ⟨by decide +kernel, by decide +kernel, hB⟩, (-8 : Int16), 0, ?_, ?_, by decide, ?_⟩
  · decide +kernel
  · decide +kernel
  · rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, show (4096 : UInt64) * UInt64.ofNat 1 = 4096 from rfl]

theorem syscallInit_not_hostSafe (x : Input) (hSp : x.initStackSp = sbpfInitStackSp)
    (hResp : HostRespectsPrivate (privOf x) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler) :
    ¬ HostSafePriv syscallInitProg syscallInitEntryCert syscallInitHelperCerts (privOf x) x := by
  intro H
  have r0 := @Reach.entry syscallInitProg syscallInitEntryCert syscallInitHelperCerts x
  have r1 := Reach.body r0 (b := (syscallInitProg.entry.blocks[0]!)) rfl
  have r2 := Reach.callee (dst := none) (name := "sysA") (args := #[])
    (ss := [.call none "siblingB" #[], .constImm 1 0])
    (hf := syscallInitHelperA) (hc := syscallInitHelperCerts[0]'(by unfold syscallInitHelperCerts; decide)) r1 rfl rfl
      (List.getElem_mem _) rfl
  have r3 := Reach.body r2 (b := (syscallInitHelperA.blocks[0]!)) rfl
  have r4 := Reach.plain r3 (ir' := _) rfl
  have r5 := Reach.plain r4 (ir' := _) rfl
  have r6 := Reach.plain r5 (ir' := _) rfl
  have hS := H _ _ _ _ _ _ _ _ _ _ r6 _ (fun _ _ => rfl) hResp
  unfold SyscallArgsSafe at hS
  simp only [] at hS
  have hB : syscallInitHelperCerts[1]'(by unfold syscallInitHelperCerts; decide) ∈
      nodeCerts syscallInitEntryCert syscallInitHelperCerts syscallInitProg 2 := by
    show _ ∈ (syscallInitHelperCerts.filter fun hc => hc.func.name == siblingSpillB.name)
    exact List.mem_filter.mpr ⟨List.getElem_mem _, by decide⟩
  refine hS (x.initStackSp + 4096 + LeanSVM.Compiler.Proofs.signExt16 (-8)) (priv_mem x) ⟨0, ?_, ?_⟩
  · show 0 < (8 : UInt64).toNat
    decide
  · show x.initStackSp + 4096 + LeanSVM.Compiler.Proofs.signExt16 (-8) = x.initStackSp + 4096 + LeanSVM.Compiler.Proofs.signExt16 (-8) + UInt64.ofNat 0
    rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]

/-- The conjunct of `FullReplayCertificate.hostSafe` (StrictElfDischarge.lean:188) is refuted for a concrete,
    contract-satisfying serialized input and Toly's own `syscallInitProg` + certificates. -/
theorem syscallInit_hostSafe_field_false (progId : Pubkey) :
    ∃ (x : Input) (s : SvmState), RuntimeInputContract x s ∧ x.initStackSp = sbpfInitStackSp ∧
      x.privateRegion = privOf x ∧
      HostRespectsPrivate (privOf x) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler ∧
      ¬ HostSafePriv syscallInitProg syscallInitEntryCert syscallInitHelperCerts (privOf x) x := by
  let emptyChain : Chain := { accts := fun _ => none }
  let okCpi : CpiHandler := defaultCpiHandler
  let s := serializeTxWithCpiSp emptyChain [] [] ByteArray.empty progId okCpi sbpfInitStackSp
  let priv := frameSpillPrivate syscallInitProg syscallInitFrameCert syscallInitEntryCert syscallInitHelperCerts
    s.stackSp
  let x := Input.ofSvmState ACC_MEM_LO s s.stackSp 0 priv
  have hPrivAcc : ∀ addr : UInt64, priv addr → addr.toNat < ACC_MEM_LO.toNat := fun addr hP => by
    have hSp0 : s.stackSp = sbpfInitStackSp := rfl
    dsimp only [priv] at hP
    rw [hSp0] at hP
    exact Nat.lt_trans (frameSpillPrivate_subset_backendPrivate (p := syscallInitProg) (by decide)
      (by decide) (by decide) (by decide) hP).2 (by decide)
  have hC0 := RuntimeInputContract.of_serializeTxWithCpiSp emptyChain [] [] ByteArray.empty
    progId okCpi sbpfInitStackSp 0 priv sbpfInitStackSp_geometry
    (by decide) (fun _ hm => nomatch hm) (by decide) hPrivAcc
  have hResp : HostRespectsPrivate (privOf x) x.hostState.cpiHandler x.hostState.cpiReturnDataHandler :=
    RuntimeCpiPrivacy.defaultCpiHandler_respects_private _
  exact ⟨x, s, hC0, rfl, rfl, hResp, syscallInit_not_hostSafe x rfl hResp⟩

#print axioms syscallInit_not_hostSafe
#print axioms syscallInit_hostSafe_field_false
end HostPriv

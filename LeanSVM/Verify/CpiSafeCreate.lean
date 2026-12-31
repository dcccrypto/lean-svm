import LeanSVM.Verify.CpiSafeFrame
import LeanSVM.Verify.CpiSafeRaw
import LeanSVM.Verify.CreateHandlerForm
import LeanSVM.Verify.DslCreateRecordRent
import LeanSVM.Verify.DslCreateRecordRun
import LeanSVM.Verify.OfferCallFrame

/-!
# A creation runs the same under the guard (`lean-svm#173`)

`Handler.createEntry` checks the address, reads the clock, runs the handler's reads, checks and writes, and then makes
the three calls of the System program. All that the program owes the certificate here follows from the handler's `safe`
and `bounded`, as `createEntry_runsSame` shows.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LeanSVM.Verify.CpiSafeCreate

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslCreateRecord
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerStackCell LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.CompileProofs
open LeanSVM.Verify.CpiInvokeClear LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiSafeBound LeanSVM.Verify.CpiSafeRaw
open LeanSVM.Verify.CpiSafeParse LeanSVM.Verify.CpiSafeEntry LeanSVM.Verify.Query LeanSVM.Verify.Handler
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiSafePda LeanSVM.Verify.CpiSafeFrame LeanSVM.Verify.CpiSafeSeeds

variable [GuardCode] {C : Clear}

/-! ## The three calls -/

private theorem transfer_eq (system from_ to_ : AccountView) (amount : UInt64) (next : SolanaM Unit) :
    (CPI.systemTransfer system from_ to_ amount >>= fun _ => next) =
      (stackAlloc 200 >>= fun buf => (storeU32 (buf + 184) 0 2 >>= fun _ => storeU64 (buf + 184) 4 amount) >>= fun _ =>
        marshalLayout .metasFirst
          { ixPtr := buf, metasPtr := buf + 40, infosPtr := buf + 72, entries := [(from_, 1, 1), (to_, 1, 0)],
            views := [from_, to_] } system ⟨buf + 184, 12⟩ >>= fun _ =>
        sysInvokeSignedC buf (buf + 72) 2 0 0 >>= fun rc => SolanaM.require (rc == 0) rc >>= fun _ => next) := by
  unfold CPI.systemTransfer marshalLayout
  simp only [writeMetasList, writeInfosList, bind_assoc, pure_bind]
  rfl

private theorem allocate_eq (system account : AccountView) (space : UInt64) (signers : Ptr) (next : SolanaM Unit) :
    (cpiExecAllocate system account space signers >>= fun _ => next) =
      (stackAlloc 128 >>= fun buf => (storeU32 (buf + 112) 0 8 >>= fun _ => storeU64 (buf + 112) 4 space) >>= fun _ =>
        marshalLayout .metasFirst
          { ixPtr := buf, metasPtr := buf + 40, infosPtr := buf + 56, entries := [(account, 1, 1)],
            views := [account], groups := signers, count := 1 } system ⟨buf + 112, 12⟩ >>= fun _ =>
        sysInvokeSignedC buf (buf + 56) 1 signers 1 >>= fun rc => SolanaM.require (rc == 0) rc >>= fun _ => next) := by
  unfold cpiExecAllocate marshalLayout
  simp only [writeMetasList, writeInfosList, bind_assoc, pure_bind]
  rfl

private theorem assign_eq (system account : AccountView) (owner signers : Ptr) (next : SolanaM Unit) :
    (cpiExecAssign system account owner signers >>= fun _ => next) =
      (stackAlloc 152 >>= fun buf => (storeU32 (buf + 112) 0 1 >>= fun _ => pubkeyCopy (buf + 112 + 4) owner) >>= fun _ =>
        marshalLayout .metasFirst
          { ixPtr := buf, metasPtr := buf + 40, infosPtr := buf + 56, entries := [(account, 1, 1)],
            views := [account], groups := signers, count := 1 } system ⟨buf + 112, 36⟩ >>= fun _ =>
        sysInvokeSignedC buf (buf + 56) 1 signers 1 >>= fun rc => SolanaM.require (rc == 0) rc >>= fun _ => next) := by
  unfold cpiExecAssign marshalLayout
  simp only [writeMetasList, writeInfosList, bind_assoc, pure_bind]
  rfl

/-- The addresses inside a frame of the stack. -/
private theorem inside {buf : Ptr} {n k : Nat} (top : buf.toNat + n ≤ stackCell.toNat) (le : k ≤ n)
    (_small : k < 2 ^ 64) : (buf + UInt64.ofNat k).toNat = buf.toNat + k := by
  have := stackCell.toNat_lt
  exact u64_add_ofNat_toNat_noWrap (by omega)

private theorem transfer_same (covers : ∀ m inv, Seen cpiPriv m inv → C m inv) {accs : List AccountView}
    {s : SvmState} (holds : Holds accs s) {system from_ to_ : AccountView} {amount : UInt64} {next : SolanaM Unit}
    (systemIn : system ∈ accs) (fromIn : from_ ∈ accs) (toIn : to_ ∈ accs) (room : AllocBound.frameTop callDepthCpi + 200 ≤ s.stackSp.toNat)
    (rest : ∀ w, Holds accs w → Lowered 200 s w → Same C next w) :
    Same C (CPI.systemTransfer system from_ to_ amount >>= fun _ => next) s := by
  rw [transfer_eq]
  have cell := holds.stack
  have top : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  refine frame_same covers holds 200 (by decide) room
    (stores := fun buf => storeU32 (buf + 184) 0 2 >>= fun _ => storeU64 (buf + 184) 4 amount)
    (L := fun buf => CpiBufLayout.mk buf (buf + 40) (buf + 72) [(from_, 1, 1), (to_, 1, 0)] [from_, to_] 0 0)
    (ix := fun buf => ⟨buf + 184, 12⟩) systemIn (fun buf nat => ?_) (fun buf nat => ?keeps)
    (fun _ _ => SeedsKept.none _ _ _) rest
  case keeps =>
    have cellSmall : stackCell.toNat + 1 < 2 ^ 64 := by decide
    have h200 : (200 : UInt64).toNat = 200 := rfl
    have at_ : ∀ k : Nat, k ≤ 200 → (buf + UInt64.ofNat k).toNat = buf.toNat + k := fun k le =>
      inside (n := 200) (by omega) le (by omega)
    have a0 : (buf + 184 + 0).toNat = buf.toNat + 184 := by
      rw [UInt64.add_zero]
      exact at_ 184 (by decide)
    have a188 : (buf + 184 + 4).toNat = buf.toNat + 188 := by
      rw [UInt64.add_assoc]
      exact at_ 188 (by decide)
    exact (keeps_store32 (by omega) (by omega)).bind fun _ => keeps_store64 (by omega) (by omega)
  have h200 : (200 : UInt64).toNat = 200 := rfl
  have at_ : ∀ k : Nat, k ≤ 200 → (buf + UInt64.ofNat k).toNat = buf.toNat + k := fun k le =>
    inside (n := 200) (by omega) le (by omega)
  have a40 : (buf + 40).toNat = buf.toNat + 40 := at_ 40 (by decide)
  have a72 : (buf + 72).toNat = buf.toNat + 72 := at_ 72 (by decide)
  have a184 : (buf + 184).toNat = buf.toNat + 184 := at_ 184 (by decide)
  have a188 : (buf + 184 + 4).toNat = buf.toNat + 188 := by
    rw [UInt64.add_assoc]
    exact at_ 188 (by decide)
  have a0 : (buf + 184 + 0).toNat = buf.toNat + 184 := by
    rw [UInt64.add_zero]
    exact a184
  have h12 : (12 : UInt64).toNat = 12 := rfl
  have hi : stackCell.toNat ≤ STACK_MEM_HI.toNat := by decide
  refine ⟨(storeU32_quiet _ _ _).bind fun _ => storeU64_quiet _ _ _, (scratch_store32 (by omega)).bind fun _ => scratch_store64 (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨Nat.le_refl _, ?_⟩, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [List.length_cons, List.length_nil, a40, a72] <;> omega
  · intro e h
    rcases List.mem_cons.1 h with rfl | h
    · exact fromIn
    · rcases List.mem_singleton.1 h with rfl
      exact toIn
  · intro a h
    rcases List.mem_cons.1 h with rfl | h
    · exact fromIn
    · rcases List.mem_singleton.1 h with rfl
      exact toIn
  · change buf.toNat ≤ (buf + 184).toNat
    omega
  · change (buf + 184).toNat + (12 : UInt64).toNat ≤ _
    omega

private theorem allocate_same (covers : ∀ m inv, Seen cpiPriv m inv → C m inv) {accs : List AccountView}
    {s : SvmState} (holds : Holds accs s) {system account : AccountView} {space : UInt64} {signers : Ptr}
    {next : SolanaM Unit} (systemIn : system ∈ accs) (accountIn : account ∈ accs) (room : AllocBound.frameTop callDepthCpi + 128 ≤ s.stackSp.toNat)
    (seeds : SeedsKept s.stackSp s.mem signers 1)
    (rest : ∀ w, Holds accs w → Lowered 128 s w → Same C next w) :
    Same C (cpiExecAllocate system account space signers >>= fun _ => next) s := by
  rw [allocate_eq]
  have cell := holds.stack
  have top : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  refine frame_same covers holds 128 (by decide) room
    (stores := fun buf => storeU32 (buf + 112) 0 8 >>= fun _ => storeU64 (buf + 112) 4 space)
    (L := fun buf => CpiBufLayout.mk buf (buf + 40) (buf + 56) [(account, 1, 1)] [account] signers 1)
    (ix := fun buf => ⟨buf + 112, 12⟩) systemIn (fun buf nat => ?_) (fun buf nat => ?keeps)
    (fun _ _ => seeds) rest
  case keeps =>
    have cellSmall : stackCell.toNat + 1 < 2 ^ 64 := by decide
    have h128 : (128 : UInt64).toNat = 128 := rfl
    have at_ : ∀ k : Nat, k ≤ 128 → (buf + UInt64.ofNat k).toNat = buf.toNat + k := fun k le =>
      inside (n := 128) (by omega) le (by omega)
    have a0 : (buf + 112 + 0).toNat = buf.toNat + 112 := by
      rw [UInt64.add_zero]
      exact at_ 112 (by decide)
    have a116 : (buf + 112 + 4).toNat = buf.toNat + 116 := by
      rw [UInt64.add_assoc]
      exact at_ 116 (by decide)
    exact (keeps_store32 (by omega) (by omega)).bind fun _ => keeps_store64 (by omega) (by omega)
  have h128 : (128 : UInt64).toNat = 128 := rfl
  have at_ : ∀ k : Nat, k ≤ 128 → (buf + UInt64.ofNat k).toNat = buf.toNat + k := fun k le =>
    inside (n := 128) (by omega) le (by omega)
  have a40 : (buf + 40).toNat = buf.toNat + 40 := at_ 40 (by decide)
  have a56 : (buf + 56).toNat = buf.toNat + 56 := at_ 56 (by decide)
  have a112 : (buf + 112).toNat = buf.toNat + 112 := at_ 112 (by decide)
  have a116 : (buf + 112 + 4).toNat = buf.toNat + 116 := by
    rw [UInt64.add_assoc]
    exact at_ 116 (by decide)
  have a0 : (buf + 112 + 0).toNat = buf.toNat + 112 := by
    rw [UInt64.add_zero]
    exact a112
  have h12 : (12 : UInt64).toNat = 12 := rfl
  have hi : stackCell.toNat ≤ STACK_MEM_HI.toNat := by decide
  refine ⟨(storeU32_quiet _ _ _).bind fun _ => storeU64_quiet _ _ _, (scratch_store32 (by omega)).bind fun _ => scratch_store64 (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨Nat.le_refl _, ?_⟩, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [List.length_cons, List.length_nil, a40, a56] <;> omega
  · intro e h
    rcases List.mem_singleton.1 h with rfl
    exact accountIn
  · intro a h
    rcases List.mem_singleton.1 h with rfl
    exact accountIn
  · change buf.toNat ≤ (buf + 112).toNat
    omega
  · change (buf + 112).toNat + (12 : UInt64).toNat ≤ _
    omega

private theorem assign_same (covers : ∀ m inv, Seen cpiPriv m inv → C m inv) {accs : List AccountView}
    {s : SvmState} (holds : Holds accs s) {system account : AccountView} {owner signers : Ptr}
    {next : SolanaM Unit} (systemIn : system ∈ accs) (accountIn : account ∈ accs) (room : AllocBound.frameTop callDepthCpi + 152 ≤ s.stackSp.toNat)
    (seeds : SeedsKept s.stackSp s.mem signers 1)
    (rest : ∀ w, Holds accs w → Lowered 152 s w → Same C next w) :
    Same C (cpiExecAssign system account owner signers >>= fun _ => next) s := by
  rw [assign_eq]
  have cell := holds.stack
  have top : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  refine frame_same covers holds 152 (by decide) room
    (stores := fun buf => storeU32 (buf + 112) 0 1 >>= fun _ => pubkeyCopy (buf + 112 + 4) owner)
    (L := fun buf => CpiBufLayout.mk buf (buf + 40) (buf + 56) [(account, 1, 1)] [account] signers 1)
    (ix := fun buf => ⟨buf + 112, 36⟩) systemIn (fun buf nat => ?_) (fun buf nat => ?keeps)
    (fun _ _ => seeds) rest
  case keeps =>
    have cellSmall : stackCell.toNat + 1 < 2 ^ 64 := by decide
    have h152 : (152 : UInt64).toNat = 152 := rfl
    have at_ : ∀ k : Nat, k ≤ 152 → (buf + UInt64.ofNat k).toNat = buf.toNat + k := fun k le =>
      inside (n := 152) (by omega) le (by omega)
    have a0 : (buf + 112 + 0).toNat = buf.toNat + 112 := by
      rw [UInt64.add_zero]
      exact at_ 112 (by decide)
    have a116 : (buf + 112 + 4).toNat = buf.toNat + 116 := by
      rw [UInt64.add_assoc]
      exact at_ 116 (by decide)
    exact (keeps_store32 (by omega) (by omega)).bind fun _ => keeps_copy (by omega)
  have h152 : (152 : UInt64).toNat = 152 := rfl
  have at_ : ∀ k : Nat, k ≤ 152 → (buf + UInt64.ofNat k).toNat = buf.toNat + k := fun k le =>
    inside (n := 152) (by omega) le (by omega)
  have a40 : (buf + 40).toNat = buf.toNat + 40 := at_ 40 (by decide)
  have a56 : (buf + 56).toNat = buf.toNat + 56 := at_ 56 (by decide)
  have a112 : (buf + 112).toNat = buf.toNat + 112 := at_ 112 (by decide)
  have a116 : (buf + 112 + 4).toNat = buf.toNat + 116 := by
    rw [UInt64.add_assoc]
    exact at_ 116 (by decide)
  have a0 : (buf + 112 + 0).toNat = buf.toNat + 112 := by
    rw [UInt64.add_zero]
    exact a112
  have h36 : (36 : UInt64).toNat = 36 := rfl
  have hi : stackCell.toNat ≤ STACK_MEM_HI.toNat := by decide
  refine ⟨(storeU32_quiet _ _ _).bind fun _ => copy_quiet _ _, (scratch_store32 (by omega)).bind fun _ =>
    scratch_copy (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨Nat.le_refl _, ?_⟩, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [List.length_cons, List.length_nil, a40, a56] <;> omega
  · intro e h
    rcases List.mem_singleton.1 h with rfl
    exact accountIn
  · intro a h
    rcases List.mem_singleton.1 h with rfl
    exact accountIn
  · change buf.toNat ≤ (buf + 112).toNat
    omega
  · change (buf + 112).toNat + (36 : UInt64).toNat ≤ _
    omega

/-! ## The other steps of a creation -/

private theorem rentMinimum_quiet (space : UInt64) (bound : space ≤ 10240) :
    CpiSafeBound.Quiet (rentMinimum space bound) := by
  have rent : ∀ buf, CpiSafeBound.Quiet (getRent buf) := fun buf g c s => by
    change sysGetRent buf _ = patch g c (sysGetRent buf s)
    unfold sysGetRent
    split
    · rfl
    · split
      · rfl
      · change SvmStep.ok 0 (({ s with cpiHandler := g, callerSlots := c } : SvmState).writeBytes buf s.rent.toBytes) = _
        rw [writeBytes_patch]
        rfl
  unfold rentMinimum
  refine (stackAlloc_quiet _).bind fun buf => (rent _).bind fun rc => (require_quiet _ _).bind fun _ => ?_
  unfold loadU64
  refine (loadU64_quiet _).bind fun rate => (loadU64_quiet _).bind fun threshold =>
    (require_quiet _ _).bind fun _ => ?_
  split
  · exact Quiet.pure _
  · exact (require_quiet _ _).bind fun _ => Quiet.pure _

/-- The Rent sysvar is read into the frame below the caller's. -/
private theorem rentMinimum_keeps {space v : UInt64} {bound : space ≤ 10240} {s t : SvmState}
    (room : 32 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (aligned : s.stackSp.toNat % 8 = 0)
    (run : rentMinimum space bound s = .ok v t) : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x := by
  intro x high
  have h24 : (24 : UInt64).toNat = 24 := rfl
  have gap : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have sp : (s.stackSp - 24).toNat = s.stackSp.toNat - 24 := by rw [u64_sub_toNat_noWrap (by omega), h24]
  have nonzero : s.stackSp - 24 ≠ 0 := fun h => by
    rw [h] at sp
    change 0 = _ at sp
    omega
  unfold rentMinimum at run
  obtain ⟨_, _, alloc, run⟩ := (bind_ok_iff ..).mp run
  change SvmStep.ok (s.stackSp - 24) { s with stackSp := s.stackSp - 24 } = _ at alloc
  cases alloc
  obtain ⟨rc, u, rent, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨u', ran, -, -, -, -, -, mem⟩ :=
    (sysGetRent_spec (s.stackSp - 24) { s with stackSp := s.stackSp - 24 }).2 nonzero (by omega) (by omega)
  obtain ⟨-, rfl⟩ := SvmStep.ok.inj (ran.symm.trans rent)
  have only : ∀ {α : Type} (act : SolanaM α), PureM act → ∀ a b c, act b = .ok a c → c = b :=
    fun _ only a b c run => only b a c run
  have same : t = u' := by
    refine only _ ?_ _ _ _ run
    refine (PureM.require _ _).bind fun _ => (PureM.loadU64 _ _).bind fun _ => (PureM.loadU64 _ _).bind fun _ =>
      (PureM.require _ _).bind fun _ => ?_
    split
    · exact PureM.pure _
    · exact (PureM.require _ _).bind fun _ => PureM.pure _
  rw [same]
  exact mem x (.inr (by omega))

private theorem creatable_quiet (system payer target : AccountView) :
    CpiSafeBound.Quiet (requireCreatable system payer target) := by
  have flag : ∀ a, CpiSafeBound.Quiet (AccountView.isWritable a) := fun a => by
    intro g c s
    rfl
  have length : CpiSafeBound.Quiet (AccountView.dataLen target) := fun _ _ _ => rfl
  have system_ : CpiSafeBound.Quiet (CPI.checkSystemProg system) := by
    unfold CPI.checkSystemProg loadU64
    exact (loadU64_quiet _).bind fun _ => (loadU64_quiet _).bind fun _ => (loadU64_quiet _).bind fun _ =>
      (loadU64_quiet _).bind fun _ => require_quiet _ _
  have unowned : CpiSafeBound.Quiet (systemOwned target) := by
    unfold systemOwned
    exact (loadU64_quiet _).bind fun _ => (loadU64_quiet _).bind fun _ => (loadU64_quiet _).bind fun _ =>
      (loadU64_quiet _).bind fun _ => Quiet.pure _
  unfold requireCreatable
  exact system_.bind fun _ => (flag _).bind fun _ => (flag _).bind fun _ => (require_quiet _ _).bind fun _ =>
    (pubkeyEq_quiet _ _).bind fun _ => (require_quiet _ _).bind fun _ => length.bind fun _ =>
    unowned.bind fun _ => require_quiet _ _

private theorem emit_blind_words (words : LeanSVM.Writes) (p : Ptr) : Blind (words.emit p (pure ())) := by
  have all : ∀ l : List (UInt64 × UInt64), Blind (wordStores p l (pure ())) := fun l => by
    induction l with
    | nil => exact Blind.pure _
    | cons f rest ih =>
      obtain ⟨o, v⟩ := f
      exact (quiet_blind (storeU64_quiet _ _ _)).bind fun _ => ih
  rw [words.valid]
  exact all _

/-- **`allocateRentExempt`**: the Rent sysvar, the System program's checks and its three calls. -/
private theorem rent_same (covers : ∀ m inv, Seen cpiPriv m inv → C m inv) {accs : List AccountView}
    {s : SvmState} (holds : Holds accs s) {system payer account : AccountView} {owner signers : Ptr} {space : UInt64}
    (small : space ≤ 10240) {next : SolanaM Unit} (systemIn : system ∈ accs) (payerIn : payer ∈ accs)
    (accountIn : account ∈ accs) (room : AllocBound.frameTop callDepthCpi + 1000 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (aligned : s.stackSp.toNat % 8 = 0)
    (seeds : SeedsKept s.stackSp s.mem signers 1)
    (rest : ∀ w, Holds accs w → Lowered 504 s w → Same C next w) :
    Same C (allocateRentExempt system payer account owner space small signers >>= fun _ => next) s := by
  have shape : (allocateRentExempt system payer account owner space small signers >>= fun _ => next) =
      (rentMinimum space small >>= fun lamports => requireCreatable system payer account >>= fun _ =>
        AccountView.lamports account >>= fun held =>
        if held < lamports then
          CPI.systemTransfer system payer account (lamports - held) >>= fun _ =>
          cpiExecAllocate system account space signers >>= fun _ =>
          cpiExecAssign system account owner signers >>= fun _ => next
        else
          cpiExecAllocate system account space signers >>= fun _ =>
          cpiExecAssign system account owner signers >>= fun _ => next) := by
    unfold allocateRentExempt allocateRecord fundRecord
    simp only [bind_assoc]
    congr 1
    funext lamports
    congr 1
    funext _
    congr 1
    funext held
    split <;> simp only [pure_bind]
  rw [shape]
  obtain ⟨F, hF⟩ : ∃ F, F = AllocBound.frameTop callDepthCpi := ⟨_, rfl⟩
  have floor : F = 0x200021000 := hF.trans (by decide)
  rw [← hF] at room
  have gap : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  refine quiet_bind (rentMinimum_quiet _ _) fun lamports t rent slots => ?_
  obtain ⟨-, -, sp, -, mem⟩ := rentMinimum_ok small ⟨by omega, top⟩ aligned rent
  have kept := rentMinimum_keeps ⟨by omega, top⟩ aligned rent
  have lowT : Lowered 24 s t := ⟨by omega, by omega, fun x high _ => kept x high⟩
  have held1 : Holds accs t := holds.of_same (outside_stack mem) slots (by
    have := holds.stack
    omega)
  refine quiet_bind (creatable_quiet _ _ _) fun _ u creatable _ => ?_
  obtain rfl : u = t := (requireCreatable_ok creatable).1
  refine quiet_bind (fun _ _ _ => rfl) fun held v read _ => ?_
  obtain rfl : v = u := by cases read; rfl
  have calls : ∀ w : SvmState, Holds accs w → Lowered 224 s w →
      Same C (cpiExecAllocate system account space signers >>= fun _ =>
        cpiExecAssign system account owner signers >>= fun _ => next) w := by
    intro w heldW low
    have := low.1
    refine allocate_same covers heldW systemIn accountIn (by (try rw [← hF]); omega) (seeds_after seeds low)
      fun w1 held1 low1 => ?_
    have := low1.1
    refine assign_same covers held1 systemIn accountIn (by (try rw [← hF]); omega)
      (seeds_after (seeds_after seeds low) low1) fun w2 held2 low2 => ?_
    exact rest w2 held2 ((low.trans (low1.trans low2)).mono (by omega))
  split
  · have := lowT.1
    refine transfer_same covers held1 systemIn payerIn accountIn (by (try rw [← hF]); omega) fun w heldW low => ?_
    have low := lowT.trans low
    have := low.1
    refine allocate_same covers heldW systemIn accountIn (by (try rw [← hF]); omega) (seeds_after seeds low)
      fun w1 heldW1 low1 => ?_
    have := low1.1
    refine assign_same covers heldW1 systemIn accountIn (by (try rw [← hF]); omega)
      (seeds_after (seeds_after seeds low) low1) fun w2 heldW2 low2 => ?_
    exact rest w2 heldW2 ((low.trans (low1.trans low2)).mono (by omega))
  · exact calls _ held1 (lowT.mono (by omega))

/-! ## The token program's call -/

private theorem tokenInit_eq (token account mint : AccountView) (owner : Ptr) (next : SolanaM Unit) :
    (CPI.tokenInitializeAccount3 token account mint owner >>= fun _ => next) =
      (stackAlloc 224 >>= fun buf => (storeU8 (buf + 184) 0 18 >>= fun _ => pubkeyCopy (buf + 184 + 1) owner) >>= fun _ =>
        marshalLayout .metasFirst
          (CpiBufLayout.mk buf (buf + 40) (buf + 72) [(account, 1, 0), (mint, 0, 0)] [account, mint] 0 0) token
          ⟨buf + 184, 33⟩ >>= fun _ =>
        sysInvokeSignedC buf (buf + 72) 2 0 0 >>= fun rc => SolanaM.require (rc == 0) rc >>= fun _ => next) := by
  unfold CPI.tokenInitializeAccount3 marshalLayout
  simp only [writeMetasList, writeInfosList, bind_assoc, pure_bind]
  rfl

private theorem tokenInit_same (covers : ∀ m inv, Seen cpiPriv m inv → C m inv) {accs : List AccountView}
    {s : SvmState} (holds : Holds accs s) {token account mint : AccountView} {owner : Ptr} {next : SolanaM Unit}
    (tokenIn : token ∈ accs) (accountIn : account ∈ accs) (mintIn : mint ∈ accs) (room : AllocBound.frameTop callDepthCpi + 224 ≤ s.stackSp.toNat)
    (rest : ∀ w, Holds accs w → Lowered 224 s w → Same C next w) :
    Same C (CPI.tokenInitializeAccount3 token account mint owner >>= fun _ => next) s := by
  rw [tokenInit_eq]
  have cell := holds.stack
  have top : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  refine frame_same covers holds 224 (by decide) room
    (stores := fun buf => storeU8 (buf + 184) 0 18 >>= fun _ => pubkeyCopy (buf + 184 + 1) owner)
    (L := fun buf => CpiBufLayout.mk buf (buf + 40) (buf + 72) [(account, 1, 0), (mint, 0, 0)] [account, mint] 0 0)
    (ix := fun buf => ⟨buf + 184, 33⟩) tokenIn (fun buf nat => ?_) (fun buf nat => ?keeps)
    (fun _ _ => SeedsKept.none _ _ _) rest
  case keeps =>
    have cellSmall : stackCell.toNat + 1 < 2 ^ 64 := by decide
    have h224 : (224 : UInt64).toNat = 224 := rfl
    have at_ : ∀ k : Nat, k ≤ 224 → (buf + UInt64.ofNat k).toNat = buf.toNat + k := fun k le =>
      inside (n := 224) (by omega) le (by omega)
    have a0 : (buf + 184 + 0).toNat = buf.toNat + 184 := by
      rw [UInt64.add_zero]
      exact at_ 184 (by decide)
    have a185 : (buf + 184 + 1).toNat = buf.toNat + 185 := by
      rw [UInt64.add_assoc]
      exact at_ 185 (by decide)
    exact (keeps_store8 (by omega)).bind fun _ => keeps_copy (by omega)
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have at_ : ∀ k : Nat, k ≤ 224 → (buf + UInt64.ofNat k).toNat = buf.toNat + k := fun k le =>
    inside (n := 224) (by omega) le (by omega)
  have a40 : (buf + 40).toNat = buf.toNat + 40 := at_ 40 (by decide)
  have a72 : (buf + 72).toNat = buf.toNat + 72 := at_ 72 (by decide)
  have a184 : (buf + 184).toNat = buf.toNat + 184 := at_ 184 (by decide)
  have a185 : (buf + 184 + 1).toNat = buf.toNat + 185 := by
    rw [UInt64.add_assoc]
    exact at_ 185 (by decide)
  have a0 : (buf + 184 + 0).toNat = buf.toNat + 184 := by
    rw [UInt64.add_zero]
    exact a184
  have h33 : (33 : UInt64).toNat = 33 := rfl
  have hi : stackCell.toNat ≤ STACK_MEM_HI.toNat := by decide
  refine ⟨(storeU8_quiet _ _ _).bind fun _ => copy_quiet _ _, (scratch_store8 (by omega)).bind fun _ =>
    scratch_copy (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨Nat.le_refl _, ?_⟩, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [List.length_cons, List.length_nil, a40, a72] <;> omega
  · intro e h
    rcases List.mem_cons.1 h with rfl | h
    · exact accountIn
    · rcases List.mem_singleton.1 h with rfl
      exact mintIn
  · intro a h
    rcases List.mem_cons.1 h with rfl | h
    · exact accountIn
    · rcases List.mem_singleton.1 h with rfl
      exact mintIn
  · change buf.toNat ≤ (buf + 184).toNat
    omega
  · change (buf + 184).toNat + (33 : UInt64).toNat ≤ _
    omega

/-! ## The two creation steps -/

/-- **The record creation**: the payer's signature, the seeds, the account and the first contents. -/
private theorem create_same (covers : ∀ m inv, Seen cpiPriv m inv → C m inv) {ι α β : Type}
    (create : CreateCall ι α β) (signer : PdaSigner ι) (v : α) (slot : UInt64) (new : β) (p : Query.Cursor ι)
    {accs : List AccountView} {s : SvmState} (holds : Holds accs s) (systemIn : p.slot create.system ∈ accs)
    (payerIn : p.slot create.payer ∈ accs) (accountIn : p.slot create.address.account ∈ accs)
    (above : signer.toPdaSeeds.ptrsAbove p ACC_MEM_LO)
    (top : s.stackSp = STACK_MEM_HI - 184) :
    Same C (create.run signer v slot new p >>= fun _ => pure ()) s := by
  have shape : (create.run signer v slot new p >>= fun _ => (pure () : SolanaM Unit)) =
      (AccountView.isSigner (p.slot create.payer) >>= fun signs =>
        SolanaM.require signs Err.missingRequiredSignature >>= fun _ => signer.write p >>= fun group =>
        allocateRentExempt (p.slot create.system) (p.slot create.payer) (p.slot create.address.account) p.pid
          create.size create.small group >>= fun _ =>
        (create.contents v slot new signer.bump).emit (AccountView.dataPtr (p.slot create.address.account))
          (pure ()) >>= fun _ => pure ()) := by
    change ((AccountView.isSigner (p.slot create.payer) >>= fun signs =>
      SolanaM.require signs Err.missingRequiredSignature >>= fun _ => signer.write p >>= fun group =>
      allocateRentExempt (p.slot create.system) (p.slot create.payer) (p.slot create.address.account) p.pid
        create.size create.small group >>= fun _ =>
      (create.contents v slot new signer.bump).emit (AccountView.dataPtr (p.slot create.address.account))
        (pure ())) >>= fun _ => pure ()) = _
    simp only [bind_assoc]
  rw [shape]
  have n184 : (STACK_MEM_HI - 184).toNat = 0x20003FFF8 - 184 := by decide
  obtain ⟨H, hH⟩ : ∃ H, H = STACK_MEM_HI.toNat := ⟨_, rfl⟩
  have hi : H = 0x20003FFF8 := hH.trans (by decide)
  have lo : STACK_MEM_LO.toNat = 0x200000000 := by decide
  have floor : AllocBound.frameTop callDepthCpi = 0x200021000 := by decide
  have sp : s.stackSp.toNat = H - 184 := by rw [top, n184, hi]
  refine quiet_bind (fun _ _ _ => rfl) fun signs t0 signed _ => ?_
  obtain rfl : t0 = s := by cases signed; rfl
  refine quiet_bind (require_quiet _ _) fun _ t1 required _ => ?_
  obtain rfl : t1 = t0 := by
    unfold SolanaM.require at required
    split at required
    · injection required with _ h
      exact h.symm
    · cases required
  refine quiet_bind (signer_write_quiet (.checked signer) p) fun group t2 wrote slots2 => ?_
  have groupKept := signer_write_kept signer p (s := t1) (t := t2) (by omega)
    (by have : stackCell.toNat = H := by rw [hH]; rfl
        omega) above wrote
  obtain ⟨frame, run, shape2, above⟩ := signer.write_frame p t1 ⟨by omega, by rw [← hH]; omega⟩
  have wrote' : signer.write p t1 = .ok group t2 := wrote
  rw [run] at wrote'
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj wrote' |> fun h => h
  have s160 : (t1.stackSp - 160).toNat = t1.stackSp.toNat - 160 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by change 160 ≤ _; omega))
  have sp2 : frame.stackSp.toNat = H - 344 := by
    rw [shape2]
    change (t1.stackSp - 160).toNat = _
    omega
  have gap : H ≤ ACC_MEM_LO.toNat := by rw [hH]; decide
  have cell : stackCell.toNat = H := by rw [hH]; rfl
  have held2 : Holds accs frame := holds.of_same (fun a high => above a (by omega)) slots2 (by omega)
  have aligned : frame.stackSp.toNat % 8 = 0 := by
    rw [sp2, hi]
  refine rent_same covers held2 create.small systemIn payerIn accountIn (by omega) (by omega) aligned groupKept
    fun w _ _ => ?_
  exact same_blind ((emit_blind_words _ _).bind fun _ => Blind.pure _) w

/-- **The token account creation**: the same, owned by the token program, and `InitializeAccount3`. -/
private theorem token_same (covers : ∀ m inv, Seen cpiPriv m inv → C m inv) {ι : Type}
    (create : CreateTokenCall ι) (signer : PdaSigner ι) (p : Query.Cursor ι)
    {accs : List AccountView} {s : SvmState} (holds : Holds accs s) (systemIn : p.slot create.system ∈ accs)
    (payerIn : p.slot create.payer ∈ accs) (accountIn : p.slot create.address.account ∈ accs)
    (tokenIn : p.slot create.tokenProgram ∈ accs) (mintIn : p.slot create.mint ∈ accs)
    (above : signer.toPdaSeeds.ptrsAbove p ACC_MEM_LO)
    (top : s.stackSp = STACK_MEM_HI - 184) :
    Same C (create.run signer p >>= fun _ => pure ()) s := by
  have shape : (create.run signer p >>= fun _ => (pure () : SolanaM Unit)) =
      (AccountView.isSigner (p.slot create.payer) >>= fun signs =>
        SolanaM.require signs Err.missingRequiredSignature >>= fun _ =>
        CPI.checkTokenProg (p.slot create.tokenProgram) >>= fun _ =>
        CreateTokenCall.requireNotWrappedSol (p.slot create.mint) >>= fun _ => signer.write p >>= fun group =>
        allocateRentExempt (p.slot create.system) (p.slot create.payer) (p.slot create.address.account)
          (AccountView.keyPtr (p.slot create.tokenProgram)) 165 (by decide) group >>= fun _ =>
        CPI.tokenInitializeAccount3 (p.slot create.tokenProgram) (p.slot create.address.account)
          (p.slot create.mint) (AccountView.keyPtr (p.slot create.authority)) >>= fun _ => pure ()) := by
    change ((AccountView.isSigner (p.slot create.payer) >>= fun signs =>
      SolanaM.require signs Err.missingRequiredSignature >>= fun _ =>
      CPI.checkTokenProg (p.slot create.tokenProgram) >>= fun _ =>
      CreateTokenCall.requireNotWrappedSol (p.slot create.mint) >>= fun _ => signer.write p >>= fun group =>
      allocateRentExempt (p.slot create.system) (p.slot create.payer) (p.slot create.address.account)
        (AccountView.keyPtr (p.slot create.tokenProgram)) 165 (by decide) group >>= fun _ =>
      CPI.tokenInitializeAccount3 (p.slot create.tokenProgram) (p.slot create.address.account)
        (p.slot create.mint) (AccountView.keyPtr (p.slot create.authority))) >>= fun _ => pure ()) = _
    simp only [bind_assoc]
  rw [shape]
  have n184 : (STACK_MEM_HI - 184).toNat = 0x20003FFF8 - 184 := by decide
  obtain ⟨H, hH⟩ : ∃ H, H = STACK_MEM_HI.toNat := ⟨_, rfl⟩
  have hi : H = 0x20003FFF8 := hH.trans (by decide)
  have lo : STACK_MEM_LO.toNat = 0x200000000 := by decide
  have floor : AllocBound.frameTop callDepthCpi = 0x200021000 := by decide
  have sp : s.stackSp.toNat = H - 184 := by rw [top, n184, hi]
  refine quiet_bind (fun _ _ _ => rfl) fun signs t0 signed _ => ?_
  obtain rfl : t0 = s := by cases signed; rfl
  refine quiet_bind (require_quiet _ _) fun _ t1 required _ => ?_
  obtain rfl : t1 = t0 := by
    unfold SolanaM.require at required
    split at required
    · injection required with _ h
      exact h.symm
    · cases required
  have classic : CpiSafeBound.Quiet (CPI.checkTokenProg (p.slot create.tokenProgram)) := by
    unfold CPI.checkTokenProg loadU64
    exact (loadU64_quiet _).bind fun _ => (loadU64_quiet _).bind fun _ => (loadU64_quiet _).bind fun _ =>
      (loadU64_quiet _).bind fun _ => require_quiet _ _
  have native : CpiSafeBound.Quiet (CreateTokenCall.requireNotWrappedSol (p.slot create.mint)) := by
    unfold CreateTokenCall.requireNotWrappedSol loadU64
    exact (loadU64_quiet _).bind fun _ => (loadU64_quiet _).bind fun _ => (loadU64_quiet _).bind fun _ =>
      (loadU64_quiet _).bind fun _ => require_quiet _ _
  have pureStep : ∀ (act : SolanaM Unit), PureM act → ∀ u v, act u = .ok () v → v = u := fun _ only u v run =>
    only u () v run
  refine quiet_bind classic fun _ t3 ran3 _ => ?_
  have e3 : t3 = t1 := pureStep _ (by
    unfold CPI.checkTokenProg
    exact (PureM.loadU64 _ _).bind fun _ => (PureM.loadU64 _ _).bind fun _ => (PureM.loadU64 _ _).bind fun _ =>
      (PureM.loadU64 _ _).bind fun _ => PureM.require _ _) _ _ ran3
  subst t3
  refine quiet_bind native fun _ t4 ran4 _ => ?_
  have e4 : t4 = t1 := pureStep _ (by
    unfold CreateTokenCall.requireNotWrappedSol
    exact (PureM.loadU64 _ _).bind fun _ => (PureM.loadU64 _ _).bind fun _ => (PureM.loadU64 _ _).bind fun _ =>
      (PureM.loadU64 _ _).bind fun _ => PureM.require _ _) _ _ ran4
  subst t4
  refine quiet_bind (signer_write_quiet (.checked signer) p) fun group t2 wrote slots2 => ?_
  have groupKept := signer_write_kept signer p (s := t1) (t := t2) (by omega)
    (by have : stackCell.toNat = H := by rw [hH]; rfl
        omega) above wrote
  obtain ⟨frame, run, shape2, above⟩ := signer.write_frame p t1 ⟨by omega, by rw [← hH]; omega⟩
  have wrote' : signer.write p t1 = .ok group t2 := wrote
  rw [run] at wrote'
  obtain ⟨_, rfl⟩ := SvmStep.ok.inj wrote' |> fun h => h
  have s160 : (t1.stackSp - 160).toNat = t1.stackSp.toNat - 160 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by change 160 ≤ _; omega))
  have sp2 : frame.stackSp.toNat = H - 344 := by
    rw [shape2]
    change (t1.stackSp - 160).toNat = _
    omega
  have gap : H ≤ ACC_MEM_LO.toNat := by rw [hH]; decide
  have cell : stackCell.toNat = H := by rw [hH]; rfl
  have held2 : Holds accs frame := holds.of_same (fun a high => above a (by omega)) slots2 (by omega)
  have aligned : frame.stackSp.toNat % 8 = 0 := by
    rw [sp2, hi]
  refine rent_same covers held2 (by decide) systemIn payerIn accountIn (by omega) (by omega) aligned
    groupKept fun w heldW low => ?_
  have := low.1
  refine tokenInit_same covers heldW tokenIn accountIn mintIn (by omega) fun w' _ _ => ?_
  exact same_blind (Blind.pure _) w'

/-! ## The entry -/

/-- **A creation of any new account runs the same under the guard**, from the handler's `safe` and `bounded` alone.
`noAfter`: the handler declares nothing after the creation. -/
theorem createAccountEntry_runsSame (C : Input → Clear)
    (covers : ∀ x m inv, Seen cpiPriv m inv → C x m inv)
    {k n : Nat} {len : UInt64} {α β : Type} (new : NewAccount (Fin n) α β)
    (h : PdaSigner (Fin n) → UInt64 → Handler k (Fin n) len α β) (small : n < 2 ^ 64)
    (safe : ∀ signer now, (h signer now).toUpdateN.Safe) (bounded : ∀ signer now, (h signer now).toUpdateN.Bounded)
    (noAfter : ∀ signer now v slot made p, (h signer now).after v slot made p = Pure.pure ()) (dupErr : UInt64) :
    RunsSameGuarded C (Handler.createAccountEntry new h dupErr) := by
  intro x s contract _ _
  change Same (C x) (Handler.createAccountEntry new h dupErr ACC_MEM_LO) s
  unfold Handler.createAccountEntry
  refine signed_same new.address.gate (gateSafe_check new.address) new.owned
    (fun signer now p => ((h signer now).withStep (new.run signer)).run (Pure.pure now) p) small dupErr contract
    fun specs ixLen w' validW slotsW stack count fresh _ signer now' seedsIn => ?_
  have body := run_runsSame (C := C x) (top := STACK_MEM_HI - 184) (g := guardHandler (C x) w'.cpiHandler)
    ((h signer now').withStep (new.run signer)) (safe signer now') (bounded signer now') validW slotsW stack
    count fresh rfl now'
  refine body fun a made u standing => ?_
  change Same (C x) (new.run signer a now' made (parsedCursor specs ixLen n) >>= fun _ =>
    (h signer now').after a now' made (parsedCursor specs ixLen n)) u
  rw [show (fun _ : Unit => (h signer now').after a now' made (parsedCursor specs ixLen n)) =
    fun _ => Pure.pure () from funext fun _ => noAfter _ _ _ _ _ _]
  have accounts := standing.holds (by decide)
  cases new with
  | record create =>
    exact create_same (covers x) create signer a now' made _
      accounts (by simp) (by simp)
      (by simp) seedsIn standing.stack
  | token create =>
    exact token_same (covers x) create signer _
      accounts
      (by simp) (by simp) (by simp) (by simp) (by simp) seedsIn standing.stack

/-- **A creation runs the same under the guard**: `createEntry`, the case of a record. -/
theorem createEntry_runsSame (C : Input → Clear)
    (covers : ∀ x m inv, Seen cpiPriv m inv → C x m inv)
    {k n : Nat} {len : UInt64} {α β : Type} (create : CreateCall (Fin n) α β)
    (h : UInt64 → Handler k (Fin n) len α β) (small : n < 2 ^ 64)
    (safe : ∀ now, (h now).toUpdateN.Safe) (bounded : ∀ now, (h now).toUpdateN.Bounded)
    (noAfter : ∀ now v slot new p, (h now).after v slot new p = Pure.pure ()) (dupErr : UInt64) :
    RunsSameGuarded C (Handler.createEntry create h dupErr) :=
  createAccountEntry_runsSame C covers (.record create) (fun _ => h) small (fun _ => safe) (fun _ => bounded)
    (fun _ => noAfter) dupErr

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiSafeCreate."

end LeanSVM.Verify.CpiSafeCreate

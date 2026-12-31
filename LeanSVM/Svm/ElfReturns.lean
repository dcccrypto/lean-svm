import LeanSVM.Svm.ElfStep
import LeanSVM.Compiler.LowerSyscallFraming
import LeanSVM.Verify.HandlerCpiWriteback

/-!
# What a call hands back stays within Solana's limit on account growth (`lean-svm#173`)

With the array of account infos below the input, a called program cannot write the length that the info hands back.
So no call returns an account more than 10 KiB longer than it was at the start of the instruction, unless the caller
sent it that long.
-/

set_option autoImplicit false

namespace LeanSVM.Svm

open LeanSVM LeanSVM.Verify LeanSVM.Compiler.CompileProofs

/-- No call of the run handed an account back longer than 10 KiB over its length at the start, unless it was sent
that long. -/
def ReturnsWithinLimit (c : Chain) (metas : List TxAccMeta) (calls : List CpiCall) : Prop :=
  ∀ m ∈ metas, ∀ call ∈ calls, ∀ x ∈ call.returned, x.key = pubkeyToBytes m.key →
    x.data.length ≤ (c.acctOrEmpty m.key).data.size + MAX_PERMITTED_DATA_INCREASE.toNat ∨
      ∃ y ∈ call.sent, y.key = x.key ∧ x.data.length ≤ y.data.length

private theorem length_memReadBytes (mem : UInt64 → UInt8) (p : UInt64) (n : Nat) :
    (memReadBytes mem p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [memReadBytes, ih]

private theorem memReadBytes_same {m m' : UInt64 → UInt8} {p : UInt64} {n : Nat}
    (same : ∀ t < n, m (p + UInt64.ofNat t) = m' (p + UInt64.ofNat t)) :
    memReadBytes m p n = memReadBytes m' p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have head : m p = m' p := by simpa using same 0 (by omega)
    have tail : memReadBytes m (p + 1) n = memReadBytes m' (p + 1) n := by
      refine ih fun t ht => ?_
      have next := same (t + 1) (by omega)
      rwa [UInt64.ofNat_add, UInt64.add_comm (UInt64.ofNat t), ← UInt64.add_assoc] at next
    rw [memReadBytes, memReadBytes, head, tail]

private theorem memReadU64_same {m m' : UInt64 → UInt8} {p : UInt64}
    (same : ∀ t < 8, m (p + UInt64.ofNat t) = m' (p + UInt64.ofNat t)) : memReadU64 m p = memReadU64 m' p := by
  have h0 : m p = m' p := by simpa using same 0 (by omega)
  have h1 := same 1 (by omega)
  have h2 := same 2 (by omega)
  have h3 := same 3 (by omega)
  have h4 := same 4 (by omega)
  have h5 := same 5 (by omega)
  have h6 := same 6 (by omega)
  have h7 := same 7 (by omega)
  have s2 : p + 4 + 1 = p + UInt64.ofNat 5 := by rw [UInt64.add_assoc]; rfl
  have s3 : p + 4 + 2 = p + UInt64.ofNat 6 := by rw [UInt64.add_assoc]; rfl
  have s4 : p + 4 + 3 = p + UInt64.ofNat 7 := by rw [UInt64.add_assoc]; rfl
  simp only [memReadU64, memReadU32, s2, s3, s4]
  simp only [show (1 : UInt64) = UInt64.ofNat 1 from rfl, show (2 : UInt64) = UInt64.ofNat 2 from rfl,
    show (3 : UInt64) = UInt64.ofNat 3 from rfl, show (4 : UInt64) = UInt64.ofNat 4 from rfl]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

private theorem mem_decodeCpiInfos (mem : UInt64 → UInt8) (info : CpiAccountInfo) :
    ∀ (n : Nat) (p : UInt64), info ∈ decodeCpiInfos mem p n →
      ∃ i < n, info.infoPtr = p + UInt64.ofNat (56 * i) ∧ info.dataLen = memReadU64 mem (info.infoPtr + 16)
  | 0, _, h => by cases h
  | k + 1, p, h => by
    rw [decodeCpiInfos, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by omega, by simp, rfl⟩
    · obtain ⟨i, lt, at_, len⟩ := mem_decodeCpiInfos mem info k (p + 56) h
      refine ⟨i + 1, by omega, ?_, len⟩
      rw [at_, UInt64.add_assoc, show 56 * (i + 1) = 56 + 56 * i by omega, UInt64.ofNat_add]
      rfl

/-- An info is told by where it lies. -/
private theorem decodeCpiInfos_ext (mem : UInt64 → UInt8) (a b : CpiAccountInfo) (same : a.infoPtr = b.infoPtr) :
    ∀ (n : Nat) (p : UInt64), a ∈ decodeCpiInfos mem p n → b ∈ decodeCpiInfos mem p n → a = b := by
  have shape : ∀ (x : CpiAccountInfo) (n : Nat) (p : UInt64), x ∈ decodeCpiInfos mem p n →
      decodeCpiInfos mem x.infoPtr 1 = [x] := by
    intro x n
    induction n with
    | zero => intro p h; cases h
    | succ k ih =>
      intro p h
      rw [decodeCpiInfos, List.mem_cons] at h
      rcases h with rfl | h
      · rfl
      · exact ih _ h
  intro n p ha hb
  have l := shape a n p ha
  have r := shape b n p hb
  rw [same, r] at l
  exact (List.cons.inj l).1.symm

private theorem writebackLen_le (o n : UInt64) : (cpiWritebackDataLen o n).toNat ≤ max o.toNat n.toNat := by
  have capped : (cpiCappedDataLen o n).toNat ≤ max o.toNat n.toNat := by
    unfold cpiCappedDataLen
    split
    · split
      · omega
      · next h =>
        have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h)
        omega
    · omega
  unfold cpiWritebackDataLen
  split
  · exact capped
  · next h =>
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h)
    omega

private theorem in_range {a b n : UInt64} (room : b.toNat + n.toNat ≤ 2 ^ 64) (h : a - b < n) :
    b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n.toNat := by
  have h := UInt64.lt_iff_toNat_lt.mp h
  rw [UInt64.toNat_sub] at h
  have := a.toNat_lt
  have := b.toNat_lt
  omega

/-- One successful call, from the records of the instruction's accounts. -/
theorem call_returns_within {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {data : ByteArray}
    (bounds : AgaveTxBounds c metas signers data) (some_ : metas ≠ [])
    {ixPtr infosPtr infosLen seedsPtr seedsLen rc : UInt64} {s t : SvmState}
    (slots : s.callerSlots = callerSlotsOfSpecs ACC_MEM_LO (txAccSpecs c metas signers))
    (run : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok rc t) :
    t.callerSlots = s.callerSlots ∧
      ∃ call, t.cpiCalls = s.cpiCalls ++ [call] ∧ ReturnsWithinLimit c metas [call] := by
  unfold sysInvokeSignedC at run
  split at run
  · cases run
  next first =>
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at first
  have lens := first.2
  have below : infosPtr.toNat + 56 * infosLen.toNat < ACC_MEM_LO.toNat := of_decide_eq_true first.1.2
  dsimp only at run
  split at run
  · cases run
  next valid =>
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at valid
  split at run
  · cases run
  split at run
  · cases run
  split at run
  · cases run
  split at run
  · cases run
  next dataOk =>
  simp only [Bool.not_eq_true', Bool.not_eq_false] at dataOk
  split at run
  · cases run
  cases run
  refine ⟨rfl, _, rfl, ?_⟩
  generalize invDef : decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    s.callerProgramId s.txDataAllocated s.callerSlotPrivileges s.slot s.epochStartTimestamp s.epoch
    s.leaderScheduleEpoch s.unixTimestamp s.rent s.callerSlots = inv at valid dataOk ⊢
  have invInfos : inv.infos = decodeCpiInfos s.mem infosPtr infosLen.toNat := by rw [← invDef]; rfl
  have invSlots : inv.callerSlots = s.callerSlots := by rw [← invDef]; rfl
  generalize proposedDef : (s.cpiHandler s.mem inv).2 = proposed at dataOk ⊢
  generalize modeDef : cpiModeOf s inv = mode
  -- The accounts of the input.
  let specs := txAccSpecs c metas signers
  have specsLen : specs.length = metas.length := txAccSpecs_length c metas signers
  have total : ACC_MEM_LO.toNat + 8 + totalAccsBytes specs < 2 ^ 64 := by
    have : ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + data.size + 32 < 2 ^ 64 := bounds.2.2
    omega
  have lo : ACC_MEM_LO.toNat = 17179869184 := rfl
  have limit : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have stride : ∀ (i : Nat) (hi : i < specs.length), (specs[i]'hi).isDup = false →
      (specs[i]'hi).dataLen.toNat = (c.acctOrEmpty (metas[i]'(specsLen ▸ hi)).key).data.size ∧
      88 + (specs[i]'hi).dataLen.toNat + 10240 + 8 ≤ (specs[i]'hi).stride.toNat := by
    intro i hi fresh
    have him : i < metas.length := specsLen ▸ hi
    have fields := txAccSpecs_nonDup_fields c metas signers him fresh
    have fits := bounds.2.1 (metas[i]'him) (List.getElem_mem him)
    have add : ABI.accStrideRoundAdd.toNat = 10343 := rfl
    have len : (specs[i]'hi).dataLen.toNat = (c.acctOrEmpty (metas[i]'him).key).data.size := by
      rw [fields.2.2.2.2.2.2, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    refine ⟨len, ?_⟩
    have shape : (specs[i]'hi).stride = ((specs[i]'hi).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      unfold SerializedAccSpec.stride
      simp [fresh]
    have := (accStride_bounds (specs[i]'hi).dataLen (by omega)).1
    rw [shape]
    exact this
  have apart : ∀ i j (hi : i < specs.length) (_ : j < specs.length), i < j →
      accOffsetNat specs i + (specs[i]'hi).stride.toNat ≤ accOffsetNat specs j := by
    intro i j hi hj lt
    rw [← accOffsetNat_succ hi]
    exact accOffsetNat_mono lt (by omega)
  have inTotal : ∀ i (hi : i < specs.length),
      accOffsetNat specs i + (specs[i]'hi).stride.toNat ≤ totalAccsBytes specs :=
    fun i hi => accOffsetNat_add_stride_le_total hi
  have at_ : ∀ i (hi : i < specs.length) (off : Nat), off ≤ (specs[i]'hi).stride.toNat →
      (accPtr ACC_MEM_LO specs i + UInt64.ofNat off).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs i + off := by
    intro i hi off le
    have inside := inTotal i hi
    have base : (accPtr ACC_MEM_LO specs i).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs i := by
      have eight : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := rfl
      unfold accPtr
      rw [u64_add_ofNat_toNat_noWrap (by rw [eight]; omega), eight]
    rw [u64_add_ofNat_toNat_noWrap (by rw [base]; omega), base]
  -- What the runtime records of an active info.
  let active := cpiActiveInfos s.mem inv
  have decoded : ∀ info ∈ active, info ∈ decodeCpiInfos s.mem infosPtr infosLen.toNat := by
    intro info h
    rw [← invInfos]
    simp only [active, cpiActiveInfos, List.mem_filterMap] at h
    obtain ⟨⟨a, k⟩, member, picked⟩ := h
    split at picked
    · cases picked
      exact List.fst_mem_of_mem_zipIdx member
    · cases picked
  have nonempty : s.callerSlots.isEmpty = false := by
    cases metas with
    | nil => exact absurd rfl some_
    | cons m rest =>
      have h0 : 0 < (txAccSpecs c (m :: rest) signers).length := by rw [txAccSpecs_length]; simp
      have fresh : ((txAccSpecs c (m :: rest) signers)[0]'h0).isDup = false := by
        simp [txAccSpecs, txAccSpecsAux, findKeyIdx]
      have member := (mem_callerSlotsOfSpecs (input := ACC_MEM_LO)).mpr ⟨0, h0, fresh, rfl⟩
      rw [slots]
      cases h : callerSlotsOfSpecs ACC_MEM_LO (txAccSpecs c (m :: rest) signers) with
      | nil => rw [h] at member; cases member
      | cons _ _ => rfl
  have record : ∀ info ∈ active, ∃ i, ∃ hi : i < specs.length, (specs[i]'hi).isDup = false ∧
      info.lamportsPtr = accPtr ACC_MEM_LO specs i + UInt64.ofNat 72 ∧
      info.keyPtr = info.lamportsPtr - 64 ∧ info.ownerPtr = info.lamportsPtr - 32 ∧
      info.dataPtr = info.lamportsPtr + 16 ∧
      cpiSlotAt s.callerSlots info.lamportsPtr = some (callerSlotOfSpec (accPtr ACC_MEM_LO specs i) (specs[i]'hi)) ∧
      pubkeyToBytes (specs[i]'hi).key = memReadBytes s.mem info.keyPtr 32 ∧
      info.dataLen.toNat ≤ (specs[i]'hi).dataLen.toNat + 10240 := by
    intro info h
    have ok := valid.2
    unfold cpiAccountInfosValid at ok
    simp only [Bool.and_eq_true, List.all_eq_true] at ok
    have pinned := ok.1.1 info h
    have keyed := ok.2 info h
    simp only [cpiAccountInfoPinned, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at pinned
    obtain ⟨⟨⟨_, keyAt⟩, ownerAt⟩, dataAt⟩ := pinned
    unfold cpiInfoKeyed at keyed
    rw [invSlots] at keyed
    cases found : cpiSlotAt s.callerSlots info.lamportsPtr with
    | none =>
      rw [found] at keyed
      rw [nonempty] at keyed
      cases keyed
    | some cs =>
      rw [found] at keyed
      have len : info.dataLen.toNat ≤ cs.info.dataLen.toNat + 10240 := by
        have all := List.all_eq_true.mp lens info (decoded info h)
        rw [found] at all
        have := of_decide_eq_true all
        rwa [limit] at this
      have member : cs ∈ s.callerSlots := List.mem_of_find?_eq_some found
      have lam : cs.info.lamportsPtr = info.lamportsPtr := by
        have := List.find?_some found
        simpa using this
      rw [slots] at member
      obtain ⟨i, hi, fresh, rfl⟩ := mem_callerSlotsOfSpecs.mp member
      exact ⟨i, hi, fresh, lam.symm, keyAt, ownerAt, dataAt, rfl, by simpa [callerSlotOfSpec] using keyed, len⟩
  -- What the windows can reach.
  have grows : ∀ info ∈ active, cpiMetaAllowsWrite s.mem inv info = true →
      cpiGrowthOk inv info (memReadU64 proposed (info.infoPtr + 16)) = true := by
    intro info h writable
    have all := dataOk
    unfold cpiDataLensValid at all
    have one := List.all_eq_true.mp all info h
    simp only [Bool.and_eq_true] at one
    have two := one.2
    rw [writable] at two
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at two
    cases g : cpiGrowthOk inv info (memReadU64 proposed (info.infoPtr + 16))
    · rw [g] at two
      simp at two
    · rfl
  have newLen : ∀ info ∈ active, cpiMetaAllowsWrite s.mem inv info = true → ∀ i (hi : i < specs.length),
      cpiSlotAt s.callerSlots info.lamportsPtr = some (callerSlotOfSpec (accPtr ACC_MEM_LO specs i) (specs[i]'hi)) →
      (memReadU64 proposed (info.infoPtr + 16)).toNat ≤ info.dataLen.toNat ∨
        (memReadU64 proposed (info.infoPtr + 16)).toNat ≤ (specs[i]'hi).dataLen.toNat + 10240 := by
    intro info h writable i hi found
    have ok := grows info h writable
    unfold cpiGrowthOk at ok
    rw [invSlots, found] at ok
    rcases Bool.or_eq_true_iff.mp ok with le | le
    · exact Or.inl (UInt64.le_iff_toNat_le.mp (of_decide_eq_true le))
    · have := of_decide_eq_true le
      rw [limit] at this
      exact Or.inr this
  let windows := active.filterMap (cpiWriteWindowOf s.mem proposed inv · mode)
  have reach : ∀ w ∈ windows, ∀ a, w.contains a = true →
      (∃ i, ∃ hi : i < specs.length,
        ACC_MEM_LO.toNat + 8 + accOffsetNat specs i + 40 ≤ a.toNat ∧
        a.toNat < ACC_MEM_LO.toNat + 8 + accOffsetNat specs i + (specs[i]'hi).stride.toNat) ∨
      (∃ info ∈ active, cpiMetaAllowsWrite s.mem inv info = true ∧ w.infoPtr = info.infoPtr ∧
        w.isOwned = true ∧ w.lenChanged = true ∧ a - (info.infoPtr + 16) < 8) := by
    intro w hw a contains
    obtain ⟨info, h, made⟩ := List.mem_filterMap.mp hw
    unfold cpiWriteWindowOf at made
    split at made
    · cases made
    next writable =>
    have writable : cpiMetaAllowsWrite s.mem inv info = true := by simpa using writable
    obtain ⟨i, hi, fresh, lam, _, ownerAt, dataAt, found, _, len⟩ := record info h
    have size := (stride i hi fresh).2
    have end_ := inTotal i hi
    have lamNat : info.lamportsPtr.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs i + 72 := by
      rw [lam]; exact at_ i hi 72 (by omega)
    have inSlot : ∀ (b n : UInt64) (off : Nat), b.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs i + off →
        40 ≤ off → off + n.toNat ≤ (specs[i]'hi).stride.toNat → a - b < n →
        ACC_MEM_LO.toNat + 8 + accOffsetNat specs i + 40 ≤ a.toNat ∧
        a.toNat < ACC_MEM_LO.toNat + 8 + accOffsetNat specs i + (specs[i]'hi).stride.toNat := by
      intro b n off at' low high inside
      have := in_range (by omega) inside
      omega
    have eight : (8 : UInt64).toNat = 8 := rfl
    have thirtyTwo : (32 : UInt64).toNat = 32 := rfl
    cases made
    simp only [CpiWriteWindow.contains, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at contains
    rcases contains with lamports | ⟨owned, (owner | ⟨changed, (length | second)⟩) | dataAt'⟩
    · exact Or.inl ⟨i, hi, inSlot _ _ 72 lamNat (by omega) (by omega) lamports⟩
    · have ownerNat : info.ownerPtr.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs i + 40 := by
        rw [ownerAt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [thirtyTwo]; omega)), thirtyTwo]
        omega
      exact Or.inl ⟨i, hi, inSlot _ _ 40 ownerNat (by omega) (by omega) owner⟩
    · exact Or.inr ⟨info, h, writable, rfl, by simpa only [Bool.or_eq_true] using owned, changed, length⟩
    · have nat : (info.lamportsPtr + 8).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs i + 80 := by
        rw [u64_add_toNat_noWrap (by rw [eight]; omega), eight]
        omega
      exact Or.inl ⟨i, hi, inSlot _ _ 80 nat (by omega) (by omega) second⟩
    · have nat : info.dataPtr.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs i + 88 := by
        have sixteen : (16 : UInt64).toNat = 16 := rfl
        rw [dataAt, u64_add_toNat_noWrap (by rw [sixteen]; omega), sixteen]
        omega
      refine Or.inl ⟨i, hi, inSlot _ _ 88 nat (by omega) ?_ dataAt'⟩
      show 88 + UInt64.toNat (ite _ (cpiWritebackDataLen info.dataLen (memReadU64 proposed (info.infoPtr + 16))) 0) ≤ _
      split
      · have le := writebackLen_le info.dataLen (memReadU64 proposed (info.infoPtr + 16))
        have := newLen info h writable i hi found
        omega
      · have : (0 : UInt64).toNat = 0 := rfl
        omega
  -- The bytes that the returned accounts are read from.
  intro m hm call hc x hx xkey
  rw [List.mem_singleton] at hc
  subst hc
  simp only [cpiCallOf] at hx ⊢
  obtain ⟨info, h, rfl⟩ := List.mem_map.mp hx
  obtain ⟨k, hk, fresh, lam, keyAt, _, _, found, key, sentLen⟩ := record info h
  have hk' : k < metas.length := specsLen ▸ hk
  have size := (stride k hk fresh).2
  have end_ := inTotal k hk
  have lamNat : info.lamportsPtr.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs k + 72 := by
    rw [lam]; exact at_ k hk 72 (by omega)
  obtain ⟨j, hj, infoAt, infoLen⟩ := mem_decodeCpiInfos s.mem info _ _ (decoded info h)
  have infoNat : ∀ t < 8, (info.infoPtr + 16 + UInt64.ofNat t).toNat = infosPtr.toNat + 56 * j + 16 + t := by
    intro t ht
    have start : info.infoPtr.toNat = infosPtr.toNat + 56 * j := by
      rw [infoAt, u64_add_ofNat_toNat_noWrap (by omega)]
    have sixteen : (16 : UInt64).toNat = 16 := rfl
    have next : (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := by
      rw [u64_add_toNat_noWrap (by rw [sixteen]; omega), sixteen]
    rw [u64_add_ofNat_toNat_noWrap (by rw [next]; omega), next, start]
  generalize newMemDef : (fun a => if windows.any (·.contains a) then proposed a else s.mem a) = newMem
  -- The key is not written.
  have keyKept : memReadBytes newMem info.keyPtr 32 = memReadBytes s.mem info.keyPtr 32 := by
    refine memReadBytes_same fun t ht => ?_
    have keyNat : info.keyPtr.toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs k + 8 := by
      have sixtyFour : (64 : UInt64).toNat = 64 := rfl
      rw [keyAt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [sixtyFour]; omega)), sixtyFour]
      omega
    have aNat : (info.keyPtr + UInt64.ofNat t).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs k + 8 + t := by
      rw [u64_add_ofNat_toNat_noWrap (by omega), keyNat]
    have outside : windows.any (·.contains (info.keyPtr + UInt64.ofNat t)) = false := by
      refine List.any_eq_false.mpr fun w hw contains => ?_
      rcases reach w hw _ contains with ⟨i, hi, low, high⟩ | ⟨other, ho, _, _, _, _, length⟩
      · rcases Nat.lt_trichotomy i k with lt | rfl | gt
        · have := apart i k hi hk lt
          omega
        · omega
        · have := apart k i hk hi gt
          omega
      · obtain ⟨j', hj', otherAt, _⟩ := mem_decodeCpiInfos s.mem other _ _ (decoded other ho)
        have start : (other.infoPtr + 16).toNat = infosPtr.toNat + 56 * j' + 16 := by
          have sixteen : (16 : UInt64).toNat = 16 := rfl
          have base : other.infoPtr.toNat = infosPtr.toNat + 56 * j' := by
            rw [otherAt, u64_add_ofNat_toNat_noWrap (by omega)]
          rw [u64_add_toNat_noWrap (by rw [sixteen]; omega), sixteen, base]
        have eight : (8 : UInt64).toNat = 8 := rfl
        have := in_range (by omega) length
        omega
    rw [← newMemDef]
    simp only [outside, Bool.false_eq_true, ↓reduceIte]
  -- The length word of this info is written only by its own window.
  let own : Bool := windows.any fun w => w.isOwned && w.lenChanged && w.infoPtr == info.infoPtr
  have lengthWord : ∀ t < 8, windows.any (·.contains (info.infoPtr + 16 + UInt64.ofNat t)) = own := by
    intro t ht
    have aNat := infoNat t ht
    have sixteen : (16 : UInt64).toNat = 16 := rfl
    have eight : (8 : UInt64).toNat = 8 := rfl
    apply Bool.eq_iff_iff.mpr
    simp only [own, List.any_eq_true]
    constructor
    · rintro ⟨w, hw, contains⟩
      refine ⟨w, hw, ?_⟩
      rcases reach w hw _ contains with ⟨i, hi, low, high⟩ | ⟨other, ho, _, ptr, owned, changed, length⟩
      · omega
      · obtain ⟨j', hj', otherAt, _⟩ := mem_decodeCpiInfos s.mem other _ _ (decoded other ho)
        have base : other.infoPtr.toNat = infosPtr.toNat + 56 * j' := by
          rw [otherAt, u64_add_ofNat_toNat_noWrap (by omega)]
        have start : (other.infoPtr + 16).toNat = infosPtr.toNat + 56 * j' + 16 := by
          rw [u64_add_toNat_noWrap (by rw [sixteen]; omega), sixteen, base]
        have := in_range (by omega) length
        have same : other.infoPtr = info.infoPtr := by
          apply UInt64.toNat_inj.mp
          have mine : info.infoPtr.toNat = infosPtr.toNat + 56 * j := by
            rw [infoAt, u64_add_ofNat_toNat_noWrap (by omega)]
          omega
        simp [owned, changed, ptr, same]
    · rintro ⟨w, hw, mine⟩
      refine ⟨w, hw, ?_⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at mine
      obtain ⟨⟨owned, changed⟩, ptr⟩ := mine
      have inside : info.infoPtr + 16 + UInt64.ofNat t - (w.infoPtr + 16) < 8 := by
        rw [ptr, UInt64.add_comm (info.infoPtr + 16), UInt64.add_sub_cancel]
        refine UInt64.lt_iff_toNat_lt.mpr ?_
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), eight]
        exact ht
      simp [CpiWriteWindow.contains, owned, changed, inside]
  have word : memReadU64 newMem (info.infoPtr + 16) =
      if own then memReadU64 proposed (info.infoPtr + 16) else info.dataLen := by
    rw [infoLen]
    cases o : own
    · refine memReadU64_same fun t ht => ?_
      rw [← newMemDef]
      simp only [lengthWord t ht, o, Bool.false_eq_true, ↓reduceIte]
    · refine memReadU64_same fun t ht => ?_
      rw [← newMemDef]
      simp only [lengthWord t ht, o, ↓reduceIte]
  have within : (memReadU64 newMem (info.infoPtr + 16)).toNat ≤ info.dataLen.toNat ∨
      (memReadU64 newMem (info.infoPtr + 16)).toNat ≤ (specs[k]'hk).dataLen.toNat + 10240 := by
    rw [word]
    cases o : own
    · exact Or.inl (Nat.le_refl _)
    · have writable : cpiMetaAllowsWrite s.mem inv info = true := by
        obtain ⟨w, hw, mine⟩ := List.any_eq_true.mp o
        simp only [Bool.and_eq_true, beq_iff_eq] at mine
        obtain ⟨other, ho, made⟩ := List.mem_filterMap.mp hw
        unfold cpiWriteWindowOf at made
        split at made
        · cases made
        next writable =>
        cases made
        have : other = info :=
          decodeCpiInfos_ext s.mem other info mine.2 _ _ (decoded other ho) (decoded info h)
        subst this
        simpa using writable
      simpa using newLen info h writable k hk found
  -- What the caller reads.
  have keyRead : memReadBytes newMem info.keyPtr 32 = pubkeyToBytes m.key := by
    rw [← newMemDef]
    exact xkey
  have keyIs : (specs[k]'hk).key = m.key := by
    apply pubkeyToBytes_injective
    rw [key, ← keyKept]
    exact keyRead
  have startLen : (specs[k]'hk).dataLen.toNat = (c.acctOrEmpty m.key).data.size := by
    rw [(stride k hk fresh).1, ← (txAccSpecs_nonDup_fields c metas signers hk' fresh).1]
    exact congrArg (fun key => (c.acctOrEmpty key).data.size) keyIs
  rcases within with sent | grown
  · refine Or.inr ⟨cpiSnapshot s.mem info, List.mem_map.mpr ⟨info, h, rfl⟩, keyKept.symm, ?_⟩
    simpa only [cpiSnapshotLeft, cpiSnapshot, length_memReadBytes] using sent
  · refine Or.inl ?_
    rw [startLen, ← limit] at grown
    simpa only [cpiSnapshotLeft, cpiSnapshot, length_memReadBytes] using grown

/-- What Solana accepts of calls that return within the limit grew no account by more than it may. -/
theorem lengthsOk_of_returns {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {data : ByteArray}
    {program : Pubkey} {post : SvmState} (bounds : AgaveTxBounds c metas signers data)
    (returns : ReturnsWithinLimit c metas post.cpiCalls)
    (accepted : EndAccepted c metas signers program post) : LengthsOk c metas signers post := by
  intro i m spec hm hs first
  have listed : ((m, spec), i) ∈ (metas.zip (txAccSpecs c metas signers)).zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_zip_eq_some.mpr ⟨hm, hs⟩)
  have both := accepted _ listed first
  dsimp only at both
  have limit : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  let start := CpiAccountSnapshot.of (c.acctOrEmpty m.key)
  have startKey : start.key = pubkeyToBytes m.key := congrArg pubkeyToBytes (HandlerCpiWriteback.acctOrEmpty_key c m.key)
  have startLen : start.data.length = (c.acctOrEmpty m.key).data.size := Array.length_toList
  -- As Solana last saw it, the account is within the limit, after any number of the calls.
  have seen : ∀ n ≤ post.cpiCalls.length,
      (lastSynced (post.cpiCalls.take n) start).data.length ≤ start.data.length + 10240 := by
    intro n
    induction n with
    | zero => intro _; simp [lastSynced]
    | succ n ih =>
      intro le
      have lt : n < post.cpiCalls.length := le
      have before := ih (by omega)
      have next : lastSynced (post.cpiCalls.take (n + 1)) start =
          ((post.cpiCalls[n]).returned.find? (·.key == start.key)).getD
            (lastSynced (post.cpiCalls.take n) start) := by
        unfold lastSynced
        rw [List.take_succ_eq_append_getElem lt, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.findSome?_cons]
        cases (post.cpiCalls[n]).returned.find? (·.key == start.key) <;> rfl
      rw [next]
      cases found : (post.cpiCalls[n]).returned.find? (·.key == start.key) with
      | none => exact before
      | some x =>
        have xkey : x.key = start.key := by simpa using List.find?_some found
        rcases returns m (List.mem_of_getElem? hm) _ (List.getElem_mem lt) x (List.mem_of_find?_eq_some found)
          (xkey.trans startKey) with grown | ⟨y, sent, ykey, le_⟩
        · rw [limit, ← startLen] at grown
          exact grown
        · have made : (post.cpiCalls[n], n) ∈ post.cpiCalls.zipIdx :=
            List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt)
          have allowed := (both.1 _ made y sent (ykey.trans xkey)).1
          show x.data.length ≤ _
          by_cases same : y.data.length = (lastSynced (post.cpiCalls.take n) start).data.length
          · have : y.data.length ≤ start.data.length + 10240 := same ▸ before
            exact Nat.le_trans le_ this
          · have := (allowed same).2.1
            rw [limit] at this
            exact Nat.le_trans le_ this
  have last := seen _ (Nat.le_refl _)
  rw [List.take_length] at last
  have shown : (CpiAccountSnapshot.of (readChainAcctFromSlot post m.key
      (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i) false)).data.length =
      (post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accDataLenOffset)).toNat := by
    show (readByteArray post _ _).data.toList.length = _
    rw [Array.length_toList]
    exact Array.size_ofFn ..
  have him : i < metas.length := (List.getElem?_eq_some_iff.mp hm).1
  obtain ⟨hi, specIs⟩ := List.getElem?_eq_some_iff.mp hs
  have mIs : metas[i] = m := (List.getElem?_eq_some_iff.mp hm).2
  have fields := txAccSpecs_nonDup_fields c metas signers him (by rw [specIs]; exact first)
  have fits := bounds.2.1 m (List.mem_of_getElem? hm)
  have serialized : spec.dataLen.toNat = (c.acctOrEmpty m.key).data.size := by
    rw [← specIs, fields.2.2.2.2.2.2, mIs, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have ending := both.2.1
  change GrowsWithinLimit (pubkeyToBytes program) start _ _ at ending
  by_cases same : (post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas signers) i + ABI.accDataLenOffset)).toNat =
      (lastSynced post.cpiCalls start).data.length
  · omega
  · have := (ending (by rw [shown]; exact same)).2.1
    rw [shown, limit] at this
    omega

/-! ## Over a run of the machine -/

/-- What every step of the machine keeps of the host: the records of the accounts, and calls within the limit. -/
private def Within (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey) (e : SvmMeta) : Prop :=
  e.callerSlots = callerSlotsOfSpecs ACC_MEM_LO (txAccSpecs c metas signers) ∧ ReturnsWithinLimit c metas e.cpiCalls

/-- The records and the calls of `e` are those of `e₀`. -/
private def Same (e₀ e : SvmMeta) : Prop := e.callerSlots = e₀.callerSlots ∧ e.cpiCalls = e₀.cpiCalls

private theorem same_rfl (e : SvmMeta) : Same e e := ⟨rfl, rfl⟩

private theorem same_wb {e : SvmMeta} {s : SvmState} {p : UInt64} {bs : List UInt8} (h : Same e s.toMeta) :
    Same e (s.writeBytes p bs).toMeta := Compiler.LowerSyscallFraming.writeBytes_meta s p bs ▸ h

private theorem same_ite {α} {c : Bool} {t e : SvmStep α} {e₀ : SvmMeta}
    (ht : ∀ v s', t = .ok v s' → Same e₀ s'.toMeta) (he : ∀ v s', e = .ok v s' → Same e₀ s'.toMeta)
    {v : α} {s' : SvmState} (h : (if c then t else e) = .ok v s') : Same e₀ s'.toMeta :=
  match c with | false => he v s' h | true => ht v s' h

private theorem same_err {α} {code : UInt64} {st : SvmState} {e₀ : SvmMeta} (v : α) (s' : SvmState)
    (h : SvmStep.err code st = .ok v s') : Same e₀ s'.toMeta := nomatch h

private theorem same_ok {α} {v₀ v : α} {s s' : SvmState} {e₀ : SvmMeta} (hp : Same e₀ s.toMeta)
    (h : SvmStep.ok v₀ s = .ok v s') : Same e₀ s'.toMeta := by
  cases h
  exact hp

private theorem same_memcpy_loop (d s l : UInt64) (n : Nat) (st : SvmState) :
    Same st.toMeta (sysMemcpy.loop d s l n st).toMeta := by
  induction n generalizing st with
  | zero => exact same_rfl _
  | succ k ih =>
    unfold sysMemcpy.loop
    exact (show (st.writeU8 (d + (l.toNat - (k + 1)).toUInt64)
      (st.readU8 (s + (l.toNat - (k + 1)).toUInt64))).toMeta = st.toMeta from rfl) ▸ ih _

local macro "kept" f:ident t:tactic : tactic =>
  `(tactic| (split at *
             · cases ‹_ = some _›
               unfold $f at *
               $t
             · cases ‹_ = some _›))

open Compiler.CompileProofs in
private theorem syscall_within {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {data : ByteArray}
    (bounds : AgaveTxBounds c metas signers data) (some_ : metas ≠ []) {sym : String}
    {a : UInt64 × UInt64 × UInt64 × UInt64 × UInt64} {m m' : UInt64 → UInt8} {e e' : SvmMeta} {rv : UInt64}
    (h : solanaSyscallSem.call sym a m e = some (rv, m', e')) (within : Within c metas signers e) :
    Within c metas signers e' := by
  have of_same : Same e e' → Within c metas signers e' := fun same =>
    ⟨same.1.trans within.1, same.2 ▸ within.2⟩
  rcases a with ⟨a1, a2, a3, a4, a5⟩
  unfold solanaSyscallSem at h
  dsimp only at h
  split at h
  · unfold sysLog at h
    cases h
    exact of_same (same_rfl _)
  · unfold sysLog64 at h
    cases h
    exact of_same (same_rfl _)
  · unfold sysLogComputeUnits at h
    cases h
    exact of_same (same_rfl _)
  · refine of_same ?_
    kept sysMemcpy (exact same_ite same_err (fun _ _ => same_ite (fun _ _ h' => same_ok (same_rfl e) h')
      (fun _ _ h' => same_ok (same_memcpy_loop _ _ _ _ _) h')) ‹_›)
  · refine of_same ?_
    kept sysMemset (exact same_ite same_err (fun _ _ h' => same_ok (same_rfl _) h') ‹_›)
  · refine of_same ?_
    kept sysMemcmp (exact same_ite same_err (fun _ _ h' => same_ok (same_rfl _) h') ‹_›)
  · refine of_same ?_
    kept sysSha256 (exact same_ite same_err (fun _ _ h' => same_ok (same_wb (same_rfl _)) h') ‹_›)
  · refine of_same ?_
    kept sysKeccak256 (exact same_ite same_err (fun _ _ h' => same_ok (same_wb (same_rfl _)) h') ‹_›)
  · refine of_same ?_
    kept sysBlake3 (exact same_ite same_err (fun _ _ h' => same_ok (same_wb (same_rfl _)) h') ‹_›)
  · refine of_same ?_
    split at h
    · cases h
      unfold sysSecp256k1Recover at *
      refine same_ite same_err (fun _ _ h' => ?_) ‹_›
      dsimp only at h'
      split at h'
      · exact same_ok (same_rfl _) h'
      · split at h'
        · exact same_ite (fun _ _ h2 => same_ok (same_wb (same_rfl _)) h2) (fun _ _ h2 => same_ok (same_rfl _) h2) h'
        · exact same_ite (fun _ _ h2 => same_ok (same_rfl _) h2) (fun _ _ h2 => same_ok (same_rfl _) h2) h'
    · cases h
  · refine of_same ?_
    split at h
    · rename_i rc s' hs
      cases h
      unfold sysGetClock at hs
      exact same_ite (fun _ _ h' => same_ok (same_rfl _) h') (fun _ _ h0 => same_ite same_err (fun _ _ h' => by
        cases h'
        exact same_rfl e) h0) hs
    · cases h
  · refine of_same ?_
    split at h
    · rename_i rc s' hs
      cases h
      unfold sysGetRent at hs
      exact same_ite (fun _ _ h' => same_ok (same_rfl _) h')
        (fun _ _ h0 => same_ite same_err (fun _ _ h' => same_ok (same_wb (same_rfl _)) h') h0) hs
    · cases h
  · refine of_same ?_
    kept sysSetReturnData (exact same_ite same_err (fun _ _ h' => same_ok (same_rfl _) h') ‹_›)
  · refine of_same ?_
    split at h
    · rename_i rc s' hs
      cases h
      unfold sysGetReturnData at hs
      exact same_ite (fun _ _ h' => same_ok (same_rfl _) h')
        (fun _ _ h0 => same_ite same_err (fun _ _ h' => same_ok (same_wb (same_wb (same_rfl _))) h') h0) hs
    · cases h
  · refine of_same ?_
    split at h
    · cases h
      unfold sysCreateProgramAddress at *
      refine same_ite same_err (fun _ _ h0 => same_ite same_err (fun _ _ h' => ?_) h0) ‹_›
      generalize decodeSignerSeedGroup (SvmState.ofMemMeta m e).mem a1 a2.toNat = sd at h'
      cases sd with | none => cases h' | some _ =>
        dsimp only at h'
        exact same_ite (fun _ _ h2 => same_ite same_err (fun _ _ h3 => same_ok (same_wb (same_rfl _)) h3) h2)
          (fun _ _ h3 => same_ok (same_rfl _) h3) h'
    · cases h
  · refine of_same ?_
    split at h
    · cases h
      unfold sysTryFindProgramAddress at *
      refine same_ite same_err (fun _ _ h' => ?_) ‹_›
      generalize decodeSignerSeedGroup (SvmState.ofMemMeta m e).mem a1 a2.toNat = sd at h'
      cases sd with | none => cases h' | some seedBytes =>
        refine same_ite (fun _ _ h'' => same_ok (same_rfl _) h'') (fun _ _ h'' => ?_) h'
        unfold tryFindPdaDecoded at h''
        dsimp only at h''
        generalize tryFindPda seedBytes ((SvmState.ofMemMeta m e).readBytes a3 32) = res at h''
        cases res with | none => exact same_ok (same_rfl _) h'' | some pda =>
          cases pda with | mk _ _ =>
            unfold applyPdaResult at h''
            dsimp only at h''
            exact same_ite same_err (fun _ _ h3 => same_ok (by
              rw [Compiler.LowerSyscallFraming.writeBytes_meta]
              exact same_rfl e) h3) h''
    · cases h
  · split at h
    · rename_i rc s' hs
      cases h
      have slots : (SvmState.ofMemMeta m e).callerSlots = callerSlotsOfSpecs ACC_MEM_LO (txAccSpecs c metas signers) :=
        within.1
      obtain ⟨keeps, call, calls, ok⟩ := call_returns_within bounds some_ slots hs
      refine ⟨?_, ?_⟩
      · show s'.callerSlots = _
        rw [keeps]
        exact slots
      · show ReturnsWithinLimit c metas s'.cpiCalls
        rw [calls]
        intro meta_ hm made h_
        rcases List.mem_append.mp h_ with old | new
        · exact within.2 meta_ hm made old
        · exact ok meta_ hm made new
    · cases h
  · cases h

open Compiler.ProgramMachine in
private theorem step_within {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {data : ByteArray}
    (bounds : AgaveTxBounds c metas signers data) (some_ : metas ≠ []) {bytes rodata : ByteArray}
    {s s' : MachineState} (step : SBPF.AssembleSound.rawMachineStep? bytes rodata s = some s')
    (within : Within c metas signers s.host) : Within c metas signers s'.host := by
  unfold SBPF.AssembleSound.rawMachineStep? at step
  split at step
  · cases step
  · cases step
  split at step
  · cases step
    exact within
  next insn adv _ =>
  cases step
  unfold SBPF.AssembleSound.rawStepAt SBPF.AssembleSound.rawJump SBPF.AssembleSound.rawApplyStraight
    SBPF.AssembleSound.rawCallSyscall pushFrame popFrame
  dsimp only
  repeat' split
  all_goals try exact within
  next found =>
    exact syscall_within bounds some_ found within

/-- Every call of a run of any bytes returns within the limit. -/
theorem returns_within (so : ByteArray) {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {data : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {returns : (UInt64 → UInt8) → CpiInvocation → Option (List UInt8 × List UInt8)}
    {z : Compiler.LowerObservation.Output} (bounds : AgaveTxBounds c metas signers data)
    (run : SBPF.AssembleSound.RawMachineHalts (elfText so) (elfRodata so)
      (elfInput so (instrStart c metas signers data progId cpi linked returns)) z) :
    ReturnsWithinLimit c metas z.finalHost.cpiCalls := by
  by_cases empty : metas = []
  · intro m hm
    rw [empty] at hm
    cases hm
  obtain ⟨s0, sN, input, ⟨fuel, ran⟩, output⟩ := run
  have start : Within c metas signers s0.host := by
    rw [input.1]
    exact ⟨rfl, fun _ _ _ h => nomatch h⟩
  have every : ∀ n, Within c metas signers (SBPF.AssembleSound.rawMachineRun (elfText so) (elfRodata so) n s0).host := by
    intro n
    induction n with
    | zero => exact start
    | succ n ih =>
      rw [SBPF.AssembleSound.rawMachineRun]
      split
      · next s' step =>
        exact step_within bounds empty step ih
      · exact ih
  have last := every fuel
  rw [ran] at last
  rw [output.2.2.2]
  exact last.2

end LeanSVM.Svm

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.call_returns_within"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.lengthsOk_of_returns"
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.returns_within"

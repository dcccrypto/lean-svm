/-
  LeanSVM.Compiler.DataLenBoundsMem
  Sign-extension, dynamic SIMD-0460 memory-access bounds (`checkMemAccess_sound`, for any
  width), and serialized `data_len` header preservation (`checkWrite_preserves_headers`)
  for `checkDataLenBounds` (`aeyakovenko/lean-svm#136`).
-/
import LeanSVM.Compiler.DataLenBoundsEnv

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge

/-! ### 1. Sign-Extension Helpers -/

theorem signExt16_add_toNat {a : UInt64} {off : Int16}
    (hLo : 0 ≤ (a.toNat : Int) + off.toInt) (hHi : (a.toNat : Int) + off.toInt < 2 ^ 64) :
    ((a + signExt16 off).toNat : Int) = (a.toNat : Int) + off.toInt := by
  have h1 := a.toNat_lt
  have h2 := Int16.le_toInt off
  have h3 := Int16.toInt_lt off
  have hSE : (signExt16 off).toNat = (off.toInt % (2 ^ 64 : Int)).toNat := by
    simp [signExt16, Int64.ofInt, UInt64.toNat]
  rw [UInt64.toNat_add, hSE]
  omega

theorem signExt32_add_toNat {a : UInt64} {imm : Int32}
    (hLo : 0 ≤ (a.toNat : Int) + imm.toInt) (hHi : (a.toNat : Int) + imm.toInt < 2 ^ 64) :
    ((a + signExt32 imm).toNat : Int) = (a.toNat : Int) + imm.toInt := by
  have h1 := a.toNat_lt
  have h2 := Int32.le_toInt imm
  have h3 := Int32.toInt_lt imm
  have hSE : (signExt32 imm).toNat = (imm.toInt % (2 ^ 64 : Int)).toNat := by
    simp [signExt32, Int64.ofInt, UInt64.toNat]
  rw [UInt64.toNat_add, hSE]
  omega

theorem signExt32_sub_toNat {a : UInt64} {imm : Int32}
    (hLo : 0 ≤ (a.toNat : Int) - imm.toInt) (hHi : (a.toNat : Int) - imm.toInt < 2 ^ 64) :
    ((a - signExt32 imm).toNat : Int) = (a.toNat : Int) - imm.toInt := by
  have h1 := a.toNat_lt
  have h2 := Int32.le_toInt imm
  have h3 := Int32.toInt_lt imm
  have hSE : (signExt32 imm).toNat = (imm.toInt % (2 ^ 64 : Int)).toNat := by
    simp [signExt32, Int64.ofInt, UInt64.toNat]
  rw [UInt64.toNat_sub, hSE]
  omega

/-! ### 2. Dynamic Region-Disjointness & `checkMemAccess_sound` -/

theorem access_in_bounds_of_disjoint {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {addr : Ptr} {w : Nat}
    (hDisj : ∀ s ∈ layout.slots,
      addr.toNat + w ≤ s.dataPtr.toNat ∨ s.dataPtr.toNat + s.reserved ≤ addr.toNat) :
    AccountDataAccessInBounds (layout.liveRegions mem) addr w := by
  intro entry hMem hInt
  simp only [DataLenLayout.liveRegions, List.mem_map] at hMem
  rcases hMem with ⟨s, hsMem, rfl⟩
  have hInt' : addr.toNat < s.dataPtr.toNat + s.reserved ∧ s.dataPtr.toNat < addr.toNat + w := by
    simp only [Simd0460.StrictState.intersectsReserved, SlotLayout.liveRegion] at hInt
    exact of_decide_eq_true hInt
  rcases hDisj s hsMem with hL | hR
  · omega
  · omega

theorem access_in_bounds_of_slot {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {slot : Nat} {s : SlotLayout} {addr : Ptr} {w : Nat}
    (hLive : layout.LiveBoundsIntact mem)
    (hSlot : layout.slots[slot]? = some s)
    (hLo : s.dataPtr.toNat ≤ addr.toNat)
    (hHi : addr.toNat + w ≤ s.dataPtr.toNat + s.curDataLen mem) :
    AccountDataAccessInBounds (layout.liveRegions mem) addr w := by
  intro entry hMem hInt
  simp only [DataLenLayout.liveRegions, List.mem_map] at hMem
  rcases hMem with ⟨s', hs'Mem, rfl⟩
  have hInt' : addr.toNat < s'.dataPtr.toNat + s'.reserved ∧ s'.dataPtr.toNat < addr.toNat + w := by
    simp only [Simd0460.StrictState.intersectsReserved, SlotLayout.liveRegion] at hInt
    exact of_decide_eq_true hInt
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs'Mem
  by_cases hEq : j = slot
  · subst hEq
    have hss' : layout.slots[j] = s := by
      have h1 : layout.slots[j]? = some layout.slots[j] := List.getElem?_eq_getElem hj
      rw [h1] at hSlot
      exact Option.some.inj hSlot
    rw [hss']
    exact ⟨hLo, hHi⟩
  · have hD := layout.hDisjSlots j slot layout.slots[j] s (List.getElem?_eq_getElem hj) hSlot hEq
    have hDp1 := (layout.slots[j]).dataPtr_toNat
    have hDp2 := s.dataPtr_toNat
    have hLe := hLive s (List.mem_of_getElem? hSlot)
    omega

theorem access_in_bounds_of_header {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {slot : Nat} {s : SlotLayout} {addr : Ptr} {w : Nat}
    (hSlot : layout.slots[slot]? = some s)
    (hLo : s.basePtr.toNat ≤ addr.toNat)
    (hHi : addr.toNat + w ≤ s.basePtr.toNat + 88) :
    AccountDataAccessInBounds (layout.liveRegions mem) addr w := by
  refine access_in_bounds_of_disjoint ?_
  intro s' hs'Mem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs'Mem
  have hDp' := (layout.slots[j]).dataPtr_toNat
  by_cases hEq : j = slot
  · subst hEq
    have hss' : layout.slots[j] = s := by
      have h1 : layout.slots[j]? = some layout.slots[j] := List.getElem?_eq_getElem hj
      rw [h1] at hSlot
      exact Option.some.inj hSlot
    rw [hss'] at hDp' ⊢
    left
    omega
  · have hD := layout.hDisjSlots j slot layout.slots[j] s (List.getElem?_eq_getElem hj) hSlot hEq
    rcases hD with hL | hR
    · right
      omega
    · left
      omega

theorem access_in_bounds_below_acc {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {addr : Ptr} {w : Nat}
    (hBelow : addr.toNat + w ≤ ACC_MEM_LO.toNat) :
    AccountDataAccessInBounds (layout.liveRegions mem) addr w := by
  refine access_in_bounds_of_disjoint ?_
  intro s _
  left
  have hDp := s.dataPtr_toNat
  have hGe := s.hGeLo
  omega

theorem rodataStride_le_8 (sz : MemSize) : rodataStride sz ≤ 8 := by
  cases sz
  all_goals decide

private theorem slot_access_of_eff {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {slot : Nat} {s : SlotLayout} {addr : Ptr} {w minL : Nat} {eff : Int} {isWrite : Bool}
    (hLive : layout.LiveBoundsIntact mem)
    (hSlot : layout.slots[slot]? = some s) (hMin : minL ≤ s.curDataLen mem)
    (hAddr : (addr.toNat : Int) = (s.basePtr.toNat : Int) + 88 + eff)
    (hChk : (if isWrite then
        decide (-87 ≤ eff ∧ eff + (w : Int) ≤ -8) || decide (0 ≤ eff ∧ eff.toNat + w ≤ minL)
      else
        decide (-88 ≤ eff ∧ eff + (w : Int) ≤ 0) || decide (0 ≤ eff ∧ eff.toNat + w ≤ minL)) = true) :
    AccountDataAccessInBounds (layout.liveRegions mem) addr w := by
  have hDp := s.dataPtr_toNat
  have hCases : (-88 ≤ eff ∧ eff + (w : Int) ≤ 0) ∨ (0 ≤ eff ∧ eff.toNat + w ≤ minL) := by
    cases isWrite
    · simpa [Bool.or_eq_true, decide_eq_true_eq] using hChk
    · simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
      rcases hChk with ⟨h1, h2⟩ | hR
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr hR
  rcases hCases with ⟨_, _⟩ | ⟨_, _⟩
  · exact access_in_bounds_of_header hSlot (by omega) (by omega)
  · exact access_in_bounds_of_slot hLive hSlot (by omega) (by omega)

/-- Soundness of `checkSlotBaseAccess` at any address equal to `s.basePtr + disp`. -/
private theorem slotBase_access_sound {layout : DataLenLayout} {env : DataLenEnv}
    {mem : UInt64 → UInt8} {isWrite : Bool} {slot w : Nat} {disp : Int} {s : SlotLayout}
    {addr : Ptr} (hLive : layout.LiveBoundsIntact mem)
    (hs : layout.slots[slot]? = some s) (hMin : env.getMinLen slot ≤ s.curDataLen mem)
    (hAddr : (addr.toNat : Int) = (s.basePtr.toNat : Int) + disp)
    (hChk : checkSlotBaseAccess env isWrite slot disp w = true) :
    AccountDataAccessInBounds (layout.liveRegions mem) addr w := by
  have hShift : (if isWrite then
      decide (-87 ≤ disp - 88 ∧ disp - 88 + (w : Int) ≤ -8) ||
        decide (0 ≤ disp - 88 ∧ (disp - 88).toNat + w ≤ env.getMinLen slot)
    else
      decide (-88 ≤ disp - 88 ∧ disp - 88 + (w : Int) ≤ 0) ||
        decide (0 ≤ disp - 88 ∧ (disp - 88).toNat + w ≤ env.getMinLen slot)) = true := by
    unfold checkSlotBaseAccess at hChk
    cases isWrite
    all_goals simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk ⊢
    all_goals rcases hChk with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals first | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr ⟨by omega, by omega⟩
  exact slot_access_of_eff hLive hs hMin (by omega) hShift

/-- A header read through a walk slot stays in the slot header. -/
theorem walkReadOk_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {base : VReg} {off : Int16} {w : Nat} (hEnv : DataLenEnvHolds layout env st)
    (h : walkReadOk env base off.toInt w = true) :
    AccountDataAccessInBounds (layout.liveRegions st.mem) (st.vregs base + signExt16 off) w := by
  unfold walkReadOk at h
  split at h
  · rename_i r hw
    have hF := walkGet_sound hEnv.hWalk hw
    rcases hF with ⟨_, _, s, hs, hv⟩
    simp only [decide_eq_true_eq] at h
    have hNW := s.hNoWrap
    have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hv
    have hoLe : off.toInt < 32768 := Int16.toInt_lt off
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    refine slotBase_access_sound (env := env) (isWrite := false)
      (slot := layout.slots.length - (st.vregs r).toNat) (disp := off.toInt)
      hEnv.hLive hs (hEnv.hMinLen _ s hs) (by omega) ?_
    simp only [checkSlotBaseAccess, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
      decide_eq_true_eq]
    exact Or.inl h
  · cases h

/-- An accepted access to a buffer ends at or below `stackCell`. -/
theorem stackBuf_end {layout : DataLenLayout} {env : DataLenEnv} {mem : UInt64 → UInt8} {v : UInt64}
    {isWrite : Bool} {room w : Nat} {off : Int16} (h : PtrKindHolds layout mem v (.stackBuf room))
    (hChk : checkMemAccess env isWrite (.stackBuf room) off.toInt w = true) :
    (v + signExt16 off).toNat + w ≤ stackCell.toNat := by
  change v.toNat + room ≤ stackCell.toNat at h
  simp only [checkMemAccess, decide_eq_true_eq] at hChk
  have hCell : stackCell.toNat = 0x20003FFF8 := by decide
  have hAddr := signExt16_add_toNat (a := v) (off := off) (by omega) (by omega)
  omega

/-- General bounds soundness for any access width `w` (covering direct IR loads/stores with
    `w ∈ {1, 2, 4, 8}`, and the spans that syscalls read and write). -/
theorem checkMemAccess_sound_value {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {isWrite : Bool} {v : UInt64} {k : PtrKind} {off : Int16} {w : Nat}
    (hEnv : DataLenEnvHolds layout env st) (hBase : PtrKindHolds layout st.mem v k)
    (hChk : checkMemAccess env isWrite k off.toInt w = true) :
    AccountDataAccessInBounds (layout.liveRegions st.mem) (v + signExt16 off) w := by
  have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
  have hoLe : off.toInt < 32768 := Int16.toInt_lt off
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hM : maxTrackedDataOff.toNat = 10485760 := rfl
  cases k with
  | inputPtr =>
    simp only [checkMemAccess, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hChk
    have hVNat : v.toNat = layout.inputBase.toNat := congrArg UInt64.toNat hBase
    have hInNW := layout.hInputNW
    rcases hChk with ⟨_, h0, hw8⟩ | hSlot
    · have hAddr := signExt16_add_toNat (a := v) (off := off) (by omega) (by omega)
      refine access_in_bounds_of_disjoint fun s hsMem => Or.inl ?_
      have hDp := s.dataPtr_toNat
      have hD := layout.hInputDisj s hsMem
      omega
    · replace hSlot := hSlot.2
      cases hs : layout.slots[0]? with
      | none =>
        have hNil : layout.slots = [] := by simpa using hs
        intro entry hMem
        simp [DataLenLayout.liveRegions, hNil] at hMem
      | some s =>
        have hb : s.basePtr.toNat = layout.inputBase.toNat + 8 := by
          rw [layout.hSlot0 s hs, UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hNW := s.hNoWrap
        have hDisp : 8 ≤ off.toInt := by
          unfold checkSlotBaseAccess at hSlot
          cases isWrite
          all_goals simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
            decide_eq_true_eq] at hSlot
          all_goals rcases hSlot with ⟨_, _⟩ | ⟨_, _⟩
          all_goals omega
        have hAddr := signExt16_add_toNat (a := v) (off := off) (by omega) (by omega)
        exact slotBase_access_sound hEnv.hLive hs (hEnv.hMinLen 0 s hs) (by omega) hSlot
  | slotBase slot =>
    rcases hBase with ⟨s, hs, hEq⟩
    have hVNat : v.toNat = s.basePtr.toNat := congrArg UInt64.toNat hEq
    have hNW := s.hNoWrap
    simp only [checkMemAccess] at hChk
    have hOffGe : 0 ≤ off.toInt := by
      unfold checkSlotBaseAccess at hChk
      cases isWrite
      all_goals simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
      all_goals rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
      all_goals omega
    have hAddr := signExt16_add_toNat (a := v) (off := off) (by omega) (by omega)
    exact slotBase_access_sound hEnv.hLive hs (hEnv.hMinLen slot s hs) (by omega) hChk
  | slotData slot off0 =>
    rcases hBase with ⟨s, hs, hOffLo, hOffHi, hVNat⟩
    have hNW := s.hNoWrap
    have hMin := hEnv.hMinLen slot s hs
    have hLeRes := hEnv.hLive s (List.mem_of_getElem? hs)
    simp only [checkMemAccess] at hChk
    have hEffB : -88 ≤ off0 + off.toInt ∧ off0 + off.toInt ≤ (s.curDataLen st.mem : Int) := by
      cases isWrite
      all_goals simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
      all_goals rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
      all_goals omega
    have hAddr := signExt16_add_toNat (a := v) (off := off) (by omega) (by omega)
    exact slot_access_of_eff hEnv.hLive hs hMin (by omega) hChk
  | ixData off0 =>
    rcases hBase with ⟨hOffLo, hOffHi, hVNat⟩
    simp only [checkMemAccess, Bool.and_eq_true, Bool.not_eq_true'] at hChk
    rcases hChk with ⟨_, hR⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hR
    have hIxNW := layout.hIxNW
    have hIxGe := layout.hIxGe
    have hM1 : maxTrackedIxOff.toNat = 1280 := rfl
    have hEff : -8 ≤ off0 + off.toInt := by omega
    have hAddr := signExt16_add_toNat (a := v) (off := off) (by omega) (by omega)
    refine access_in_bounds_of_disjoint fun s hsMem => Or.inr ?_
    have hDp := s.dataPtr_toNat
    have hD := layout.hIxDisj s hsMem
    omega
  | progId =>
    change v.toNat = layout.ixBase.toNat + layout.ixLen at hBase
    simp only [checkMemAccess, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hChk
    rcases hChk with ⟨_, h1, h2⟩
    have hNW := layout.hProgNW
    have hIxGe := layout.hIxGe
    have hAddr := signExt16_add_toNat (a := v) (off := off) (by omega) (by omega)
    refine access_in_bounds_of_disjoint fun s hsMem => Or.inr ?_
    have hDp := s.dataPtr_toNat
    have hD := layout.hIxDisj s hsMem
    omega
  | stackPtr =>
    rcases hBase with ⟨hLo, hHi⟩
    have hTop := layout.hStackTop
    have hw : w ≤ 1024 := of_decide_eq_true hChk
    have hAddr := signExt16_add_toNat (a := v) (off := off) (by omega) (by omega)
    exact access_in_bounds_below_acc (by omega)
  | stackBuf room =>
    have hEnd := stackBuf_end hBase hChk
    have hCell : stackCell.toNat = 0x20003FFF8 := by decide
    exact access_in_bounds_below_acc (by omega)
  | rodataPtr =>
    simp only [PtrKindHolds] at hBase
    simp only [checkMemAccess, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hChk
    rcases hChk with ⟨_, h1, h2⟩
    have hAddr := signExt16_add_toNat (a := v) (off := off) (by omega) (by omega)
    exact access_in_bounds_below_acc (by omega)
  | slotDataLen _ | slotStrideUnaligned _ | slotStride _ | constVal _ | cmpLen _ _ _ | unknown
  | ixLen | numAccs =>
    simp [checkMemAccess] at hChk

/-- The same for the value of a register. -/
theorem checkMemAccess_sound_width {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {isWrite : Bool} {base : VReg} {off : Int16} {w : Nat}
    (hEnv : DataLenEnvHolds layout env st)
    (hChk : checkMemAccess env isWrite (env.getReg base) off.toInt w = true) :
    AccountDataAccessInBounds (layout.liveRegions st.mem) (st.vregs base + signExt16 off) w :=
  checkMemAccess_sound_value hEnv (hEnv.hRegs base) hChk

theorem checkMemAccess_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {isWrite : Bool} {base : VReg} {off : Int16} {sz : MemSize}
    (hEnv : DataLenEnvHolds layout env st)
    (hChk : checkMemAccess env isWrite (env.getReg base) off.toInt (rodataStride sz) = true) :
    AccountDataAccessInBounds (layout.liveRegions st.mem) (st.vregs base + signExt16 off)
      (rodataStride sz) :=
  checkMemAccess_sound_width hEnv hChk

/-! ### 3. Store Header-Preservation Lemmas -/

theorem loadBytes_b8_storeBytes_disjoint (mem : UInt64 → UInt8) (wAddr rAddr : UInt64)
    (sz : MemSize) (val : UInt64)
    (hNWw : wAddr.toNat + rodataStride sz < 2 ^ 64) (hNWr : rAddr.toNat + 8 < 2 ^ 64)
    (hDisj : wAddr.toNat + rodataStride sz ≤ rAddr.toNat ∨ rAddr.toNat + 8 ≤ wAddr.toNat) :
    loadBytes (storeBytes mem wAddr sz val) rAddr .b8 = loadBytes mem rAddr .b8 := by
  have hByte : ∀ (k : UInt64), k.toNat < 8 →
      storeBytes mem wAddr sz val (rAddr + k) = mem (rAddr + k) := by
    intro k hk
    have hNe : ∀ (j : UInt64), j.toNat < rodataStride sz →
        (rAddr + k == wAddr + j) = false := by
      intro j hj
      apply beq_eq_false_iff_ne.mpr
      intro hEq
      have hNat := congrArg UInt64.toNat hEq
      rw [UInt64.toNat_add, UInt64.toNat_add,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hNat
      omega
    have hNe0 : (rAddr + k == wAddr) = false := by
      have := hNe 0 (by cases sz
                        all_goals decide)
      simpa using this
    cases sz with
    | b1 => simp only [storeBytes, writeByte, hNe0, Bool.false_eq_true, ↓reduceIte]
    | b2 =>
      simp only [storeBytes, writeByte, hNe0, hNe 1 (by decide), Bool.false_eq_true, ↓reduceIte]
    | b4 =>
      simp only [storeBytes, writeByte, hNe0, hNe 1 (by decide), hNe 2 (by decide),
        hNe 3 (by decide), Bool.false_eq_true, ↓reduceIte]
    | b8 =>
      simp only [storeBytes, writeByte, hNe0, hNe 1 (by decide), hNe 2 (by decide),
        hNe 3 (by decide), hNe 4 (by decide), hNe 5 (by decide), hNe 6 (by decide),
        hNe 7 (by decide), Bool.false_eq_true, ↓reduceIte]
  have h0 : storeBytes mem wAddr sz val rAddr = mem rAddr := by
    simpa using hByte 0 (by decide)
  simp only [loadBytes, h0, hByte 1 (by decide), hByte 2 (by decide), hByte 3 (by decide),
    hByte 4 (by decide), hByte 5 (by decide), hByte 6 (by decide), hByte 7 (by decide)]

private theorem loadBytes_b1_storeBytes_disjoint (mem : UInt64 → UInt8) (wAddr rAddr : UInt64)
    (sz : MemSize) (val : UInt64) (hNWw : wAddr.toNat + rodataStride sz < 2 ^ 64)
    (hDisj : wAddr.toNat + rodataStride sz ≤ rAddr.toNat ∨ rAddr.toNat + 1 ≤ wAddr.toNat) :
    loadBytes (storeBytes mem wAddr sz val) rAddr .b1 = loadBytes mem rAddr .b1 := by
  have hNe : ∀ (j : UInt64), j.toNat < rodataStride sz → (rAddr == wAddr + j) = false := by
    intro j hj
    apply beq_eq_false_iff_ne.mpr
    intro hEq
    have hNat := congrArg UInt64.toNat hEq
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at hNat
    omega
  have hNe0 : (rAddr == wAddr) = false := by
    have := hNe 0 (by cases sz
                      all_goals decide)
    simpa using this
  have h0 : storeBytes mem wAddr sz val rAddr = mem rAddr := by
    cases sz with
    | b1 => simp only [storeBytes, writeByte, hNe0, Bool.false_eq_true, ↓reduceIte]
    | b2 =>
      simp only [storeBytes, writeByte, hNe0, hNe 1 (by decide), Bool.false_eq_true, ↓reduceIte]
    | b4 =>
      simp only [storeBytes, writeByte, hNe0, hNe 1 (by decide), hNe 2 (by decide),
        hNe 3 (by decide), Bool.false_eq_true, ↓reduceIte]
    | b8 =>
      simp only [storeBytes, writeByte, hNe0, hNe 1 (by decide), hNe 2 (by decide),
        hNe 3 (by decide), hNe 4 (by decide), hNe 5 (by decide), hNe 6 (by decide),
        hNe 7 (by decide), Bool.false_eq_true, ↓reduceIte]
  simp only [loadBytes, h0]

theorem slot_headers_agree_of_disj {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {wAddr : Ptr} {sz : MemSize} {val : UInt64}
    (hNWw : wAddr.toNat + rodataStride sz < 2 ^ 64)
    (hIn : wAddr.toNat + rodataStride sz ≤ layout.inputBase.toNat ∨
      layout.inputBase.toNat + 8 ≤ wAddr.toNat)
    (hIxL : wAddr.toNat + rodataStride sz ≤ layout.ixBase.toNat - 8 ∨
      layout.ixBase.toNat ≤ wAddr.toNat)
    (hDisj : ∀ s ∈ layout.slots,
      (wAddr.toNat + rodataStride sz ≤ s.basePtr.toNat + 80 ∨ s.basePtr.toNat + 88 ≤ wAddr.toNat) ∧
      (wAddr.toNat + rodataStride sz ≤ s.basePtr.toNat ∨ s.basePtr.toNat + 1 ≤ wAddr.toNat)) :
    layout.HeadersAgree mem (storeBytes mem wAddr sz val) := by
  have hInNW := layout.hInputNW
  have hIxNW := layout.hIxNW
  have hIxGe := layout.hIxGe
  have hSub := layout.ixBase_sub_toNat
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  rotate_left
  · exact loadBytes_b8_storeBytes_disjoint _ _ _ _ _ hNWw (by omega) hIn
  · exact loadBytes_b8_storeBytes_disjoint _ _ _ _ _ hNWw (by omega)
      (by rcases hIxL with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))
  have hNW := s.hNoWrap
  have h80 : (s.basePtr + ABI.accDataLenOffset).toNat = s.basePtr.toNat + 80 := by
    rw [UInt64.toNat_add, show ABI.accDataLenOffset.toNat = 80 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨loadBytes_b8_storeBytes_disjoint _ _ _ _ _ hNWw (by omega)
    (by rcases (hDisj s hs).1 with hL | hR
        · left
          omega
        · right
          omega), loadBytes_b1_storeBytes_disjoint _ _ _ _ _ hNWw (hDisj s hs).2⟩

/-- A store below the input region changes no header. -/
theorem headersAgree_below_acc {layout : DataLenLayout} {mem : UInt64 → UInt8} {wAddr : Ptr}
    {sz : MemSize} {val : UInt64} (hEnd : wAddr.toNat + rodataStride sz ≤ ACC_MEM_LO.toNat) :
    layout.HeadersAgree mem (storeBytes mem wAddr sz val) := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hInLo := layout.hInputGe
  have hIxGe := layout.hIxGe
  refine slot_headers_agree_of_disj (by omega) (Or.inl (by omega)) (Or.inl (by omega)) fun s _ => ?_
  have hGe := s.hGeLo
  exact ⟨Or.inl (by omega), Or.inl (by omega)⟩

private theorem slot_write_headers_agree {layout : DataLenLayout} {mem : UInt64 → UInt8}
    {slot : Nat} {s : SlotLayout} {wAddr : Ptr} {sz : MemSize} {val : UInt64}
    (hLive : layout.LiveBoundsIntact mem) (hSlot : layout.slots[slot]? = some s)
    (hRange : (s.basePtr.toNat + 1 ≤ wAddr.toNat ∧ wAddr.toNat + rodataStride sz ≤ s.basePtr.toNat + 80) ∨
      (s.basePtr.toNat + 88 ≤ wAddr.toNat ∧
        wAddr.toNat + rodataStride sz ≤ s.basePtr.toNat + 88 + s.curDataLen mem)) :
    layout.HeadersAgree mem (storeBytes mem wAddr sz val) := by
  have hNW := s.hNoWrap
  have hLeRes := hLive s (List.mem_of_getElem? hSlot)
  have hMemS := List.mem_of_getElem? hSlot
  have hAbove := layout.hInputDisj s hMemS
  have hBelow := layout.hIxDisj s hMemS
  refine slot_headers_agree_of_disj (by rcases hRange with ⟨_, _⟩ | ⟨_, _⟩
                                        all_goals omega)
    (Or.inr (by rcases hRange with ⟨_, _⟩ | ⟨_, _⟩
                all_goals omega))
    (Or.inl (by rcases hRange with ⟨_, _⟩ | ⟨_, _⟩
                all_goals omega)) fun s' hs' => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs'
  by_cases hEqIdx : j = slot
  · subst hEqIdx
    have hss : layout.slots[j] = s := by
      have h1 : layout.slots[j]? = some layout.slots[j] := List.getElem?_eq_getElem hj
      rw [h1] at hSlot
      exact Option.some.inj hSlot
    rw [hss]
    rcases hRange with ⟨_, _⟩ | ⟨_, _⟩
    · exact ⟨Or.inl (by omega), Or.inr (by omega)⟩
    · exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
  · have hD := layout.hDisjSlots j slot layout.slots[j] s (List.getElem?_eq_getElem hj) hSlot hEqIdx
    rcases hD with hL | hR
    · rcases hRange with ⟨_, _⟩ | ⟨_, _⟩
      all_goals exact ⟨Or.inr (by omega), Or.inr (by omega)⟩
    · rcases hRange with ⟨_, _⟩ | ⟨_, _⟩
      all_goals exact ⟨Or.inl (by omega), Or.inl (by omega)⟩

private theorem slotBase_write_headers {layout : DataLenLayout} {env : DataLenEnv}
    {mem : UInt64 → UInt8} {slot : Nat} {disp : Int} {s : SlotLayout} {addr : Ptr}
    {sz : MemSize} {val : UInt64} (hLive : layout.LiveBoundsIntact mem)
    (hs : layout.slots[slot]? = some s) (hMin : env.getMinLen slot ≤ s.curDataLen mem)
    (hAddr : (addr.toNat : Int) = (s.basePtr.toNat : Int) + disp)
    (hChk : checkSlotBaseAccess env true slot disp (rodataStride sz) = true) :
    layout.HeadersAgree mem (storeBytes mem addr sz val) := by
  simp only [checkSlotBaseAccess, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
  exact slot_write_headers_agree hLive hs
    (by rcases hChk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩)

theorem checkWrite_preserves_headers {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {base : VReg} {off : Int16} {sz : MemSize} {val : UInt64}
    (hEnv : DataLenEnvHolds layout env st)
    (hChk : checkMemAccess env true (env.getReg base) off.toInt (rodataStride sz) = true)
    (hIn : env.getReg base = .inputPtr → 0 < layout.slots.length) :
    layout.HeadersAgree st.mem (storeBytes st.mem (st.vregs base + signExt16 off) sz val) := by
  have hBase := hEnv.hRegs base
  have hw8 := rodataStride_le_8 sz
  have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
  have hoLe : off.toInt < 32768 := Int16.toInt_lt off
  have hM : maxTrackedDataOff.toNat = 10485760 := rfl
  cases hk : env.getReg base with
  | inputPtr =>
    rw [hk] at hBase hChk
    simp only [checkMemAccess, Bool.not_true, Bool.false_and, Bool.false_or,
      Bool.and_eq_true] at hChk
    replace hChk := hChk.2
    cases hs : layout.slots[0]? with
    | none =>
      have hNil : layout.slots = [] := by simpa using hs
      have hPos := hIn hk
      rw [hNil] at hPos
      cases hPos
    | some s =>
      have hVNat : (st.vregs base).toNat = layout.inputBase.toNat := congrArg UInt64.toNat hBase
      have hInNW := layout.hInputNW
      have hb : s.basePtr.toNat = layout.inputBase.toNat + 8 := by
        rw [layout.hSlot0 s hs, UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hNW := s.hNoWrap
      have hDisp : 8 ≤ off.toInt := by
        simp only [checkSlotBaseAccess, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
        rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
        all_goals omega
      have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
      exact slotBase_write_headers hEnv.hLive hs (hEnv.hMinLen 0 s hs) (by omega) hChk
  | slotBase slot =>
    rw [hk] at hBase hChk
    rcases hBase with ⟨s, hs, hEq⟩
    have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hEq
    have hNW := s.hNoWrap
    simp only [checkMemAccess] at hChk
    have hOffGe : 0 ≤ off.toInt := by
      simp only [checkSlotBaseAccess, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
      rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
      all_goals omega
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    exact slotBase_write_headers hEnv.hLive hs (hEnv.hMinLen slot s hs) (by omega) hChk
  | slotData slot off0 =>
    rw [hk] at hBase hChk
    rcases hBase with ⟨s, hs, hOffLo, hOffHi, hVNat⟩
    have hMin := hEnv.hMinLen slot s hs
    have hNW := s.hNoWrap
    have hLeRes := hEnv.hLive s (List.mem_of_getElem? hs)
    simp only [checkMemAccess, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off)
      (by rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
          all_goals omega)
      (by rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
          all_goals omega)
    exact slot_write_headers_agree hEnv.hLive hs
      (by rcases hChk with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩)
  | stackBuf room =>
    rw [hk] at hBase hChk
    have hEnd := stackBuf_end hBase hChk
    exact headersAgree_below_acc (by
      have hCell : stackCell.toNat = 0x20003FFF8 := by decide
      have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
      omega)
  | stackPtr =>
    rw [hk] at hBase
    rcases hBase with ⟨hLo, hHi⟩
    have hTop := layout.hStackTop
    have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    exact headersAgree_below_acc (by omega)
  | ixLen | numAccs | progId | ixData _ | rodataPtr | slotDataLen _ | slotStrideUnaligned _ | slotStride _
  | constVal _ | cmpLen _ _ _ | unknown =>
    rw [hk] at hChk
    simp [checkMemAccess] at hChk

/-- An accepted store through a pointer into an account writes at or above `ACC_MEM_LO`. -/
theorem accWrite_above {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {base : VReg} {off : Int16} {w : Nat}
    (hEnv : DataLenEnvHolds layout env st)
    (hChk : checkMemAccess env true (env.getReg base) off.toInt w = true)
    (hKind : match env.getReg base with | .inputPtr | .slotBase _ | .slotData _ _ => True | _ => False) :
    ACC_MEM_LO.toNat ≤ (st.vregs base + signExt16 off).toNat ∧
      (st.vregs base + signExt16 off).toNat + 8 < 2 ^ 64 := by
  have hBase := hEnv.hRegs base
  have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
  have hoLe : off.toInt < 32768 := Int16.toInt_lt off
  have hM : maxTrackedDataOff.toNat = 10485760 := rfl
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  cases hk : env.getReg base with
  | inputPtr =>
    rw [hk] at hBase hChk
    simp only [checkMemAccess, Bool.not_true, Bool.false_and, Bool.false_or, Bool.and_eq_true,
      checkSlotBaseAccess, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
    have hVNat : (st.vregs base).toNat = layout.inputBase.toNat := congrArg UInt64.toNat hBase
    have hInNW := layout.hInputNW
    have hInGe := layout.hInputGe
    have hIxNW := layout.hIxNW
    have hIxGe := layout.hIxGe
    have hDisp : 8 ≤ off.toInt := by
      rcases hChk.2 with ⟨_, _⟩ | ⟨_, _⟩
      all_goals omega
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    omega
  | slotBase slot =>
    rw [hk] at hBase hChk
    rcases hBase with ⟨s, hs, hEq⟩
    have hVNat : (st.vregs base).toNat = s.basePtr.toNat := congrArg UInt64.toNat hEq
    have hNW := s.hNoWrap
    have hGe := s.hGeLo
    simp only [checkMemAccess, checkSlotBaseAccess, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
    have hDisp : 0 ≤ off.toInt := by
      rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
      all_goals omega
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    omega
  | slotData slot off0 =>
    rw [hk] at hBase hChk
    rcases hBase with ⟨s, hs, hOffLo, hOffHi, hVNat⟩
    have hNW := s.hNoWrap
    have hGe := s.hGeLo
    simp only [checkMemAccess, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hChk
    have hMin := hEnv.hMinLen slot s hs
    have hLeRes := hEnv.hLive s (List.mem_of_getElem? hs)
    have hEff : -88 ≤ off0 + off.toInt ∧ off0 + off.toInt ≤ env.getMinLen slot := by
      rcases hChk with ⟨_, _⟩ | ⟨_, _⟩
      all_goals omega
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    omega
  | stackPtr | stackBuf _ | ixLen | numAccs | progId | ixData _ | rodataPtr | slotDataLen _ | slotStrideUnaligned _
  | slotStride _ | constVal _ | cmpLen _ _ _ | unknown =>
    rw [hk] at hKind
    exact hKind.elim

/-- No accepted store touches the count in `stackCell`: frames end below `stackTop`, buffers end at the
    cell, and account data is above it. -/
theorem checkWrite_keeps_cell {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {base : VReg} {off : Int16} {sz : MemSize} {val : UInt64}
    (hEnv : DataLenEnvHolds layout env st)
    (hChk : checkMemAccess env true (env.getReg base) off.toInt (rodataStride sz) = true)
    (hTop : layout.stackTop ≤ stackCell.toNat) :
    loadBytes (storeBytes st.mem (st.vregs base + signExt16 off) sz val) stackCell .b8 =
      loadBytes st.mem stackCell .b8 := by
  have hBase := hEnv.hRegs base
  have hw8 := rodataStride_le_8 sz
  have hoGe : -32768 ≤ off.toInt := Int16.le_toInt off
  have hoLe : off.toInt < 32768 := Int16.toInt_lt off
  have hCell : stackCell.toNat = 0x20003FFF8 := by decide
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  suffices h : (st.vregs base + signExt16 off).toNat + rodataStride sz ≤ stackCell.toNat ∨
      (stackCell.toNat + 8 ≤ (st.vregs base + signExt16 off).toNat ∧
        (st.vregs base + signExt16 off).toNat + 8 < 2 ^ 64) by
    exact loadBytes_b8_storeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega)
  cases hk : env.getReg base with
  | inputPtr | slotBase _ | slotData _ _ =>
    have := accWrite_above hEnv hChk (by rw [hk]; trivial)
    omega
  | stackPtr =>
    rw [hk] at hBase
    rcases hBase with ⟨hLo, hHi⟩
    have hAddr := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
    omega
  | stackBuf room =>
    rw [hk] at hBase hChk
    exact Or.inl (stackBuf_end hBase hChk)
  | ixLen | numAccs | progId | ixData _ | rodataPtr | slotDataLen _ | slotStrideUnaligned _ | slotStride _
  | constVal _ | cmpLen _ _ _ | unknown =>
    rw [hk] at hChk
    simp [checkMemAccess] at hChk

/-- A word in a stack buffer whose bytes a memory change leaves alone stays known. -/
theorem word_kept {layout : DataLenLayout} {env : DataLenEnv} {st : IRState} {mem' : UInt64 → UInt8} {c : WordFact}
    (hEnv : DataLenEnvHolds layout env st) (hAg : layout.HeadersAgree st.mem mem') (hMem : c ∈ env.words)
    (hLoad : loadBytes mem' (st.vregs c.base + UInt64.ofNat c.off) .b8 =
      loadBytes st.mem (st.vregs c.base + UInt64.ofNat c.off) .b8) :
    WordHolds layout mem' (st.vregs c.base) c := by
  unfold WordHolds
  rw [hLoad]
  exact ptrKindHolds_of_headersAgree hAg (hEnv.hWords c hMem)

/-- Where a word of a stack buffer lies. -/
theorem wordInBuf_at {layout : DataLenLayout} {env : DataLenEnv} {st : IRState} {c : WordFact}
    (hEnv : DataLenEnvHolds layout env st) (h : env.wordInBuf c = true) :
    (st.vregs c.base + UInt64.ofNat c.off).toNat = (st.vregs c.base).toNat + c.off ∧
      (st.vregs c.base).toNat + c.off + 8 ≤ stackCell.toNat := by
  have hCell : stackCell.toNat = 0x20003FFF8 := by decide
  unfold DataLenEnv.wordInBuf at h
  split at h
  · rename_i room hk
    have hB := hEnv.hRegs c.base
    rw [hk] at hB
    change (st.vregs c.base).toNat + room ≤ stackCell.toNat at hB
    have hOff := of_decide_eq_true h
    refine ⟨?_, by omega⟩
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show c.off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  · cases h

/-- After an accepted store the words that `storeWord` keeps or records are right. -/
theorem storeWord_sound {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    {base : VReg} {off : Int16} {sz : MemSize} {val : UInt64} {k : PtrKind}
    (hEnv : DataLenEnvHolds layout env st)
    (hChk : checkMemAccess env true (env.getReg base) off.toInt (rodataStride sz) = true)
    (hk : PtrKindHolds layout st.mem val k)
    (hAg : layout.HeadersAgree st.mem (storeBytes st.mem (st.vregs base + signExt16 off) sz val)) :
    ∀ c ∈ (env.storeWord base off.toInt (rodataStride sz) k).words,
      WordHolds layout (storeBytes st.mem (st.vregs base + signExt16 off) sz val) (st.vregs c.base) c := by
  have hw8 := rodataStride_le_8 sz
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hCell : stackCell.toNat = 0x20003FFF8 := by decide
  have hKept : ∀ c ∈ env.words.filter (fun c => env.wordInBuf c && env.storeMisses base off.toInt (rodataStride sz) c),
      WordHolds layout (storeBytes st.mem (st.vregs base + signExt16 off) sz val) (st.vregs c.base) c := by
    intro c hc
    simp only [List.mem_filter, Bool.and_eq_true] at hc
    obtain ⟨hMem, hBuf, hMiss⟩ := hc
    obtain ⟨hAt, hEnd⟩ := wordInBuf_at hEnv hBuf
    refine word_kept hEnv hAg hMem ?_
    unfold DataLenEnv.storeMisses at hMiss
    split at hMiss
    · rename_i room hr
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hMiss
      obtain ⟨hBase, hSep⟩ := hMiss
      have hB := hEnv.hRegs base
      rw [hr] at hB hChk
      change (st.vregs base).toNat + room ≤ stackCell.toNat at hB
      simp only [checkMemAccess, decide_eq_true_eq] at hChk
      have hW := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
      rw [hBase] at hAt hEnd ⊢
      exact loadBytes_b8_storeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega)
    · rename_i hr
      have := accWrite_above hEnv hChk (by rw [hr]; trivial)
      exact loadBytes_b8_storeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega)
    · rename_i hr
      have := accWrite_above hEnv hChk (by rw [hr]; trivial)
      exact loadBytes_b8_storeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega)
    · rename_i hr
      have := accWrite_above hEnv hChk (by rw [hr]; trivial)
      exact loadBytes_b8_storeBytes_disjoint _ _ _ _ _ (by omega) (by omega) (by omega)
    · cases hMiss
  intro c hc
  unfold DataLenEnv.storeWord at hc
  dsimp only at hc
  split at hc
  · rename_i room hr
    dsimp only at hc
    split at hc
    · rename_i hNew
      rcases List.mem_cons.mp hc with rfl | hc
      · simp only [Bool.and_eq_true, beq_iff_eq] at hNew
        obtain rfl : sz = .b8 := by
          cases sz
          all_goals first | rfl | cases hNew.1
        rw [hr] at hChk
        simp only [checkMemAccess, decide_eq_true_eq] at hChk
        have hB := hEnv.hRegs base
        rw [hr] at hB
        change (st.vregs base).toNat + room ≤ stackCell.toNat at hB
        have hW := signExt16_add_toNat (a := st.vregs base) (off := off) (by omega) (by omega)
        have hAt : st.vregs base + UInt64.ofNat off.toInt.toNat = st.vregs base + signExt16 off := by
          refine UInt64.toNat_inj.mp ?_
          rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show off.toInt.toNat < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (by omega)]
          omega
        unfold WordHolds
        dsimp only
        rw [hAt, loadBytes_storeBytes_b8_same]
        exact ptrKindHolds_of_headersAgree hAg hk
      · exact hKept c hc
    · exact hKept c hc
  · exact hKept c hc

end LeanSVM.Compiler.DataLenBounds

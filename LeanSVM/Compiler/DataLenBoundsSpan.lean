/-
  LeanSVM.Compiler.DataLenBoundsSpan
  The host calls of `syscallSpans` (`sol_memcpy_`, `sol_memset_`, `sol_memcmp_`, `sol_get_return_data`,
  `sol_secp256k1_recover`) under `checkDataLenBounds` (`aeyakovenko/lean-svm#332`): an accepted span is in bounds, and
  what an accepted call writes misses every header the check relies on and the count in `stackCell`.
-/
import LeanSVM.Compiler.DataLenBoundsSyscall
import LeanSVM.Compiler.SpillCell

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.SpillReachability (Away writeU32_away writeBytes_away memset_away memcpy_away)

/-! ### 1. Arguments and lengths -/

theorem argKind_holds {layout : DataLenLayout} {env : DataLenEnv} {st : IRState}
    (hEnv : DataLenEnvHolds layout env st) (args : Array VReg) (i : Nat) :
    PtrKindHolds layout st.mem (callArg st args i) (argKind env args i) := by
  unfold callArg argKind
  cases args[i]? with
  | none => trivial
  | some r => exact hEnv.hRegs r

/-- A length the check knows is the length at run time. -/
theorem SpanLen.known_eq {layout : DataLenLayout} {env : DataLenEnv} {st : IRState} {args : Array VReg}
    (hEnv : DataLenEnvHolds layout env st) {len : SpanLen} {w : Nat}
    (h : len.known (argKind env args) = some w) : len.width (callArg st args) = w := by
  have hk := argKind_holds hEnv args
  cases len with
  | bytes n => exact Option.some.inj h
  | arg i | ifArg i n =>
    have hi := hk i
    simp only [SpanLen.known] at h
    split at h
    · rename_i v hv
      rw [hv] at hi
      change callArg st args i = v at hi
      simpa only [SpanLen.width, hi] using Option.some.inj h
    · cases h

/-- An accepted span that is not empty is an accepted access at the register that holds its pointer. -/
theorem checkSpan_access {layout : DataLenLayout} {env : DataLenEnv} {st : IRState} {args : Array VReg} {sp : Span}
    (hEnv : DataLenEnvHolds layout env st) (hOk : checkSpan env args sp = true)
    (hPos : 0 < sp.len.width (callArg st args)) :
    ∃ r, callArg st args sp.ptr = st.vregs r + signExt16 0 ∧
      checkMemAccess env sp.isWrite (env.getReg r) (0 : Int16).toInt (sp.len.width (callArg st args)) = true := by
  unfold checkSpan at hOk
  split at hOk
  · rename_i w hw
    rw [SpanLen.known_eq hEnv hw] at hPos ⊢
    have hNe : (w == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    rw [hNe, Bool.false_or] at hOk
    unfold argKind at hOk
    unfold callArg
    cases hr : args[sp.ptr]? with
    | none =>
      rw [hr] at hOk
      cases hOk
    | some r =>
      rw [hr] at hOk
      exact ⟨r, by rw [show signExt16 (0 : Int16) = 0 from rfl, UInt64.add_zero]; rfl, hOk⟩
  · cases hOk

/-- An accepted span that is not empty is in bounds. -/
theorem span_in_bounds {layout : DataLenLayout} {env : DataLenEnv} {st : IRState} {args : Array VReg} {sp : Span}
    (hEnv : DataLenEnvHolds layout env st) (hOk : checkSpan env args sp = true)
    (hPos : 0 < sp.len.width (callArg st args)) :
    AccountDataAccessInBounds (layout.liveRegions st.mem) (callArg st args sp.ptr)
      (sp.len.width (callArg st args)) := by
  obtain ⟨r, hAddr, hMa⟩ := checkSpan_access hEnv hOk hPos
  rw [hAddr]
  exact checkMemAccess_sound_width hEnv hMa

/-! ### 2. An accepted write misses the headers and the cell -/

/-- The bytes the check relies on: the account count, `ix_len`, the marker and `data_len` of every slot, and the count
    in `stackCell` when no frame reaches it. -/
def Relied (layout : DataLenLayout) (p : UInt64) : Prop :=
  (layout.inputBase.toNat ≤ p.toNat ∧ p.toNat < layout.inputBase.toNat + 8) ∨
  (layout.ixBase.toNat ≤ p.toNat + 8 ∧ p.toNat < layout.ixBase.toNat) ∨
  (∃ s ∈ layout.slots, p.toNat = s.basePtr.toNat ∨
    (s.basePtr.toNat + 80 ≤ p.toNat ∧ p.toNat < s.basePtr.toNat + 88)) ∨
  (layout.stackTop ≤ stackCell.toNat ∧ stackCell.toNat ≤ p.toNat ∧ p.toNat < stackCell.toNat + 8)

theorem write_misses_relied {layout : DataLenLayout} {env : DataLenEnv} {st : IRState} {v p : UInt64} {k : PtrKind}
    {w : Nat} (hEnv : DataLenEnvHolds layout env st) (hk : PtrKindHolds layout st.mem v k)
    (hOk : checkMemAccess env true k 0 w = true) (hp : Relied layout p) : Away v w p := by
  have hAcc : ACC_MEM_LO.toNat = 0x400000000 := rfl
  have hCell : stackCell.toNat = 0x20003FFF8 := by decide
  have hM : maxTrackedDataOff.toNat = 10485760 := rfl
  have hInGe := layout.hInputGe
  have hIxGe := layout.hIxGe
  have below : v.toNat + w ≤ ACC_MEM_LO.toNat →
      (layout.stackTop ≤ stackCell.toNat → v.toNat + w ≤ stackCell.toNat) → Away v w p := by
    intro hA hC
    refine Or.inr ⟨by omega, Or.inr ?_⟩
    rcases hp with h | h | ⟨s, _, h⟩ | h
    · omega
    · omega
    · have := s.hGeLo
      omega
    · have := hC h.1
      omega
  cases k with
  | stackPtr =>
    have hw : w ≤ 1024 := of_decide_eq_true hOk
    have hTop := layout.hStackTop
    have hHi := hk.2
    exact below (by omega) (by omega)
  | stackBuf room =>
    have hw := of_decide_eq_true hOk
    change v.toNat + room ≤ stackCell.toNat at hk
    exact below (by omega) (by omega)
  | slotData slot off =>
    obtain ⟨s, hs, _, _, hv⟩ := hk
    have hMem := List.mem_of_getElem? hs
    have hNW := s.hNoWrap
    have hGe := s.hGeLo
    have hMin := hEnv.hMinLen slot s hs
    have hRes := hEnv.hLive s hMem
    have hIn := layout.hInputDisj s hMem
    have hIx := layout.hIxDisj s hMem
    simp only [checkMemAccess, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hOk
    have hSpan : (s.basePtr.toNat + 1 ≤ v.toNat ∧ v.toNat + w ≤ s.basePtr.toNat + 80) ∨
        (s.basePtr.toNat + 88 ≤ v.toNat ∧ v.toNat + w ≤ s.basePtr.toNat + 88 + s.reserved) := by omega
    refine Or.inr ⟨by omega, ?_⟩
    rcases hp with h | h | ⟨s', hs', h⟩ | h
    · omega
    · omega
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs'
      by_cases hEq : j = slot
      · subst hEq
        obtain rfl : layout.slots[j] = s := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hs)
        omega
      · have := layout.hDisjSlots j slot _ s (List.getElem?_eq_getElem hj) hs hEq
        omega
    · omega
  | inputPtr =>
    simp only [checkMemAccess, checkSlotBaseAccess, ↓reduceIte, Bool.not_true, Bool.false_and, Bool.false_or,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hOk
    omega
  | slotBase slot =>
    simp only [checkMemAccess, checkSlotBaseAccess, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hOk
    omega
  | slotDataLen _ | slotStrideUnaligned _ | slotStride _ | ixData _ | ixLen | progId | numAccs | rodataPtr
  | constVal _ | cmpLen _ _ _ | unknown => simp [checkMemAccess] at hOk

private theorem word_eq_of_bytes {m1 m2 : UInt64 → UInt8} {q : UInt64} (hNW : q.toNat + 8 < 2 ^ 64)
    (h : ∀ p : UInt64, q.toNat ≤ p.toNat → p.toNat < q.toNat + 8 → m2 p = m1 p) :
    loadBytes m2 q .b8 = loadBytes m1 q .b8 := by
  have hB : ∀ (k : UInt64), k.toNat < 8 → m2 (q + k) = m1 (q + k) := by
    intro k hk
    have hAt : (q + k).toNat = q.toNat + k.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact h _ (by omega) (by omega)
  have h0 : m2 q = m1 q := by simpa using hB 0 (by decide)
  simp only [loadBytes, h0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide),
    hB 4 (by decide), hB 5 (by decide), hB 6 (by decide), hB 7 (by decide)]

theorem agree_of_relied {layout : DataLenLayout} {m1 m2 : UInt64 → UInt8}
    (h : ∀ p, Relied layout p → m2 p = m1 p) : layout.HeadersAgree m1 m2 ∧ CellKept layout m1 m2 := by
  have hIxGe := layout.hIxGe
  have hIxNW := layout.hIxNW
  have hInNW := layout.hInputNW
  have hSub := layout.ixBase_sub_toNat
  have hCell : stackCell.toNat = 0x20003FFF8 := by decide
  refine ⟨⟨fun s hs => ⟨?_, ?_⟩, ?_, ?_⟩, fun hTop => ?_⟩
  · have hNW := s.hNoWrap
    have hAt : (s.basePtr + ABI.accDataLenOffset).toNat = s.basePtr.toNat + 80 := by
      rw [UInt64.toNat_add, show ABI.accDataLenOffset.toNat = 80 from rfl, Nat.mod_eq_of_lt (by omega)]
    exact word_eq_of_bytes (by omega) fun p _ _ => h p (.inr (.inr (.inl ⟨s, hs, .inr ⟨by omega, by omega⟩⟩)))
  · simp only [loadBytes, h s.basePtr (.inr (.inr (.inl ⟨s, hs, .inl rfl⟩)))]
  · exact word_eq_of_bytes (by omega) fun p _ _ => h p (.inl ⟨by omega, by omega⟩)
  · exact word_eq_of_bytes (by omega) fun p _ _ => h p (.inr (.inl ⟨by omega, by omega⟩))
  · exact word_eq_of_bytes (by omega) fun p _ _ => h p (.inr (.inr (.inr ⟨hTop, by omega, by omega⟩)))

/-! ### 3. What the calls write -/

private theorem memcpy_cpiHandler {dst src len : UInt64} {s s' : SvmState}
    (h : sysMemcpy dst src len s = .ok () s') : s'.cpiHandler = s.cpiHandler := by
  have loop : ∀ n st, (sysMemcpy.loop dst src len n st).cpiHandler = st.cpiHandler := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun st => ih _
  rw [sysMemcpy_eq_loop] at h
  split at h
  · cases h
  · cases h
    exact loop _ _

/-- A call of `syscallSpans` changes no byte outside the spans it writes, and keeps the CPI handler. -/
theorem spanCall_frame {sym : String} {st : IRState} {args : Array VReg} {md md' : SvmMeta} {rv : UInt64}
    {mem' : UInt64 → UInt8} (hSym : (!(syscallSpans sym).isEmpty) = true)
    (hCall : solanaSyscallSem.call sym (evalCallArgs st args) st.mem md = some (rv, mem', md')) :
    md'.cpiHandler = md.cpiHandler ∧ ∀ p,
      (∀ sp ∈ syscallSpans sym, sp.isWrite = true →
        Away (callArg st args sp.ptr) (sp.len.width (callArg st args)) p) →
      mem' p = st.mem p := by
  have e0 : (evalCallArgs st args).1 = callArg st args 0 := by
    simp only [evalCallArgs, callArg]
    split
    all_goals simp [*]
  have e1 : (evalCallArgs st args).2.1 = callArg st args 1 := by
    simp only [evalCallArgs, callArg]
    split
    all_goals simp [*]
  have e2 : (evalCallArgs st args).2.2.1 = callArg st args 2 := by
    simp only [evalCallArgs, callArg]
    split
    all_goals simp [*]
  have e3 : (evalCallArgs st args).2.2.2.1 = callArg st args 3 := by
    simp only [evalCallArgs, callArg]
    split
    all_goals simp [*]
  unfold syscallSpans at hSym ⊢
  split at hSym
  · rename_i h
    obtain rfl := eq_of_beq h
    simp only [solanaSyscallSem, e0, e1, e2] at hCall
    split at hCall
    · rename_i s' hR
      cases hCall
      refine ⟨memcpy_cpiHandler hR, fun p hp => ?_⟩
      exact memcpy_away _ _ _ _ _ _ (Nat.le_refl _) (hp ⟨true, 0, .arg 2⟩ (by simp) rfl) hR
    · cases hCall
  split at hSym
  · rename_i h
    obtain rfl := eq_of_beq h
    simp only [solanaSyscallSem, e0, e1, e2] at hCall
    split at hCall
    · rename_i s' hR
      cases hCall
      refine ⟨?_, fun p hp => ?_⟩
      · unfold sysMemset at hR
        split at hR
        · cases hR
        · cases hR
          rfl
      · exact memset_away _ _ _ _ _ _ (Nat.le_refl _) (hp ⟨true, 0, .arg 2⟩ (by simp) rfl) hR
    · cases hCall
  split at hSym
  · rename_i h
    obtain rfl := eq_of_beq h
    simp only [solanaSyscallSem, e0, e1, e2, e3] at hCall
    split at hCall
    · rename_i s' hR
      cases hCall
      unfold sysMemcmp at hR
      split at hR
      · cases hR
      · cases hR
        exact ⟨rfl, fun p hp => writeU32_away _ _ _ _ (hp ⟨true, 3, .bytes 4⟩ (by simp) rfl)⟩
    · cases hCall
  split at hSym
  · rename_i h
    obtain rfl := eq_of_beq h
    simp only [solanaSyscallSem, e0, e1, e2] at hCall
    split at hCall
    · rename_i rc s' hR
      cases hCall
      unfold sysGetReturnData at hR
      dsimp only at hR
      split at hR
      · cases hR
        exact ⟨rfl, fun _ _ => rfl⟩
      rename_i hLen
      split at hR
      · cases hR
      cases hR
      refine ⟨?_, fun p hp => ?_⟩
      · exact writeBytes_cpiHandler.trans writeBytes_cpiHandler
      · have hNe : (callArg st args 1 == 0) = false := beq_eq_false_iff_ne.mpr fun h0 => hLen (by simp [h0])
        have hId := hp ⟨true, 2, .ifArg 1 32⟩ (by simp) rfl
        simp only [SpanLen.width, hNe, Bool.false_eq_true, ↓reduceIte] at hId
        refine (writeBytes_away _ _ _ _ (Nat.le_of_eq (pad32_length _)) hId).trans ?_
        refine writeBytes_away _ _ _ _ ?_ (hp ⟨true, 0, .arg 1⟩ (by simp) rfl)
        rw [List.length_take]
        exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
    · cases hCall
  split at hSym
  · rename_i h
    obtain rfl := eq_of_beq h
    simp only [solanaSyscallSem, e0, e1, e2, e3] at hCall
    split at hCall
    · rename_i rc s' hR
      cases hCall
      unfold sysSecp256k1Recover at hR
      split at hR
      · cases hR
      split at hR
      · cases hR
        exact ⟨rfl, fun _ _ => rfl⟩
      dsimp only at hR
      split at hR
      · rename_i pk _
        split at hR
        · rename_i hSize
          cases hR
          refine ⟨writeBytes_cpiHandler, fun p hp => ?_⟩
          refine writeBytes_away _ _ _ _ ?_ (hp ⟨true, 3, .bytes 64⟩ (by simp) rfl)
          exact Nat.le_of_eq (eq_of_beq hSize)
        · cases hR
          exact ⟨rfl, fun _ _ => rfl⟩
      · split at hR
        all_goals
          cases hR
          exact ⟨rfl, fun _ _ => rfl⟩
    · cases hCall
  · cases hSym

/-- A call of `syscallSpans` whose spans are accepted keeps the headers, the cell and the CPI handler. -/
theorem spans_preserve {layout : DataLenLayout} {env : DataLenEnv} {st : IRState} {sym : String} {args : Array VReg}
    {rv : UInt64} {mem' : UInt64 → UInt8} {md md' : SvmMeta} (hEnv : DataLenEnvHolds layout env st)
    (hCall : solanaSyscallSem.call sym (evalCallArgs st args) st.mem md = some (rv, mem', md'))
    (hSym : (!(syscallSpans sym).isEmpty) = true) (hOk : ∀ sp ∈ syscallSpans sym, checkSpan env args sp = true) :
    (layout.HeadersAgree st.mem mem' ∧ CellKept layout st.mem mem') ∧ md'.cpiHandler = md.cpiHandler := by
  obtain ⟨hHandler, hFrame⟩ := spanCall_frame hSym hCall
  refine ⟨agree_of_relied fun p hp => hFrame p fun sp hSp hWrite => ?_, hHandler⟩
  have h := hOk sp hSp
  unfold checkSpan at h
  split at h
  · rename_i w hw
    rw [SpanLen.known_eq hEnv hw]
    rcases Bool.or_eq_true _ _ |>.mp h with h0 | h
    · exact Or.inl (eq_of_beq h0)
    · rw [hWrite] at h
      exact write_misses_relied hEnv (argKind_holds hEnv args sp.ptr) h hp
  · cases h

end LeanSVM.Compiler.DataLenBounds

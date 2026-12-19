import Lean
import LeanSVM.Verify.TypedCodec
import LeanSVM.Verify.TypedAccounts
import LeanSVM.Verify.ChainLiveness
import LeanSVM.Verify.ProgramTrace

namespace LeanSVM.Verify

open LeanSVM

/-! ### 3. Zero-Overhead Instruction Parsers, `svm_dispatch`, & Bounded `UInt64` Loops -/

@[inline] def readIxTag (ix : ByteSlice) (err : UInt64 := Err.invalidInstructionData) : SolanaM UInt8 := do
  SolanaM.require (ix.len >= 1) err
  loadU8 ix.ptr 0

@[inline] def readIxU8 (ix : ByteSlice) (off : UInt64) (err : UInt64 := Err.invalidInstructionData) : SolanaM UInt8 := do
  SolanaM.require (ix.len >= off + 1) err
  loadU8 ix.ptr off

@[inline] def readIxU64 (ix : ByteSlice) (off : UInt64) (err : UInt64 := Err.invalidInstructionData) : SolanaM UInt64 := do
  SolanaM.require (ix.len >= off + 8) err
  loadU64 ix.ptr off

theorem readIxTag_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {err : UInt64} {op : UInt8} {s' : SvmState}
    (h : readIxTag { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } err b.sPre = .ok op s') :
    s' = b.sPre ∧ 1 ≤ ix.size ∧ op = byteArrayRead ix 0 := by
  unfold readIxTag at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, hReq, hLd⟩
  obtain ⟨hGe, hs1⟩ := (require_ok_iff ..).mp hReq
  rw [hs1] at hLd
  obtain ⟨hOpEq, hs'⟩ := (loadU8_ok_iff ..).mp hLd
  have hIxNW := b.hB.2.2
  have hIxSz : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hFit : 1 ≤ ix.size := by
    have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
    rw [hIxSz] at hLe; exact hLe
  have hB0 := serializeTx_ix_byte c metas signers ix progId hIxNW (i := 0) (by omega)
  rw [show (UInt64.ofNat 0) = 0 from rfl] at hB0
  exact ⟨hs', hFit, hOpEq.trans (by simpa [TxSlotBundle.specs, TxSlotBundle.sPre, SvmState.readU8] using hB0)⟩

theorem readIxU8_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {off err : UInt64} (hOffNW : off.toNat + 1 < 2 ^ 64) {v : UInt8} {s s' : SvmState}
    (hMem : ∀ x, inSpan (afterAccsPtr ACC_MEM_LO b.specs + 8 + off) 1 x → s.mem x = b.sPre.mem x)
    (h : readIxU8 { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } off err s = .ok v s') :
    s' = s ∧ off.toNat + 1 ≤ ix.size ∧ v = byteArrayRead ix off.toNat := by
  unfold readIxU8 at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, hReq, hLd⟩
  obtain ⟨hGe, hs1⟩ := (require_ok_iff ..).mp hReq
  rw [hs1] at hLd
  obtain ⟨hVEq, hs'⟩ := (loadU8_ok_iff ..).mp hLd
  have hIxNW := b.hB.2.2
  have hIxSz : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hFit : off.toNat + 1 ≤ ix.size := by
    have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
    rw [hIxSz, u64_add_toNat_noWrap (by rw [h1]; exact hOffNW), h1] at hLe; exact hLe
  have hAg : s.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + off) =
      b.sPre.readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + off) :=
    hMem _ ⟨Nat.le_refl _, by omega⟩
  have hB0 := serializeTx_ix_byte c metas signers ix progId hIxNW (i := off.toNat) (by omega)
  rw [UInt64.ofNat_toNat] at hB0
  exact ⟨hs', hFit, hVEq.trans (hAg.trans hB0)⟩

theorem readIxU64_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {off err : UInt64} (hOffNW : off.toNat + 8 < 2 ^ 64) {v : UInt64} {s s' : SvmState}
    (hMem : ∀ x, inSpan (afterAccsPtr ACC_MEM_LO b.specs + 8 + off) 8 x → s.mem x = b.sPre.mem x)
    (h : readIxU64 { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } off err s = .ok v s') :
    s' = s ∧ off.toNat + 8 ≤ ix.size ∧ v = byteArrayReadU64 ix off.toNat := by
  unfold readIxU64 at h
  rcases (bind_ok_iff ..).mp h with ⟨_, s1, hReq, hLd⟩
  obtain ⟨hGe, hs1⟩ := (require_ok_iff ..).mp hReq
  rw [hs1] at hLd
  obtain ⟨hVEq, hs'⟩ := (loadU64_ok_iff ..).mp hLd
  have hIxNW := b.hB.2.2
  have hIxSz : (UInt64.ofNat ix.size).toNat = ix.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hFit : off.toNat + 8 ≤ ix.size := by
    have hLe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hGe)
    rw [hIxSz, u64_add_toNat_noWrap (by rw [h8]; exact hOffNW), h8] at hLe; exact hLe
  dsimp only [TxSlotBundle.specs] at *
  have hLo8 : (ACC_MEM_LO + 8).toNat = ACC_MEM_LO.toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [h8]; omega), h8]
  have hAfter : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers)).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) := by
    unfold afterAccsPtr accPtr
    change (ACC_MEM_LO + 8 + UInt64.ofNat (totalAccsBytes (txAccSpecs c metas signers))).toNat = _
    rw [u64_add_ofNat_toNat_noWrap (by rw [hLo8]; omega), hLo8]
  have hAfter8 : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hAfter, h8]; omega), hAfter, h8]
  have hOffAddr : (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + off).toNat =
      ACC_MEM_LO.toNat + 8 + totalAccsBytes (txAccSpecs c metas signers) + 8 + off.toNat := by
    rw [u64_add_toNat_noWrap (by rw [hAfter8]; omega), hAfter8]
  have hAg : s.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + off) =
      b.sPre.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + off) :=
    readU64_eq_of_memEqRange (by rw [hOffAddr]; omega) hMem
  have hRb : byteArrayReadU64 ix off.toNat = b.sPre.readU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 + off) := by
    have hEq := byteArrayReadU64_eq_of_bytes (a := ix)
      (b := readByteArray b.sPre (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8) ix.size) (off := off.toNat)
      (fun j hj => by
        rw [byteArrayRead_readByteArray b.sPre _ ix.size (off.toNat + j) (by omega)]
        exact (serializeTx_ix_byte c metas signers ix progId hIxNW (i := off.toNat + j) (by omega)).symm)
    rw [hEq, byteArrayReadU64_readByteArray b.sPre _ ix.size off.toNat hFit (by rw [hAfter8]; omega),
        UInt64.ofNat_toNat]
  exact ⟨hs', hFit, hVEq.trans (hAg.trans hRb.symm)⟩

theorem readIxU8_pre {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {off err : UInt64} (hOffNW : off.toNat + 1 < 2 ^ 64) {v : UInt8} {s' : SvmState}
    (h : readIxU8 { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } off err b.sPre = .ok v s') :
    s' = b.sPre ∧ off.toNat + 1 ≤ ix.size ∧ v = byteArrayRead ix off.toNat :=
  readIxU8_bundle b hOffNW (fun _ _ => rfl) h

theorem readIxU64_pre {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {off err : UInt64} (hOffNW : off.toNat + 8 < 2 ^ 64) {v : UInt64} {s' : SvmState}
    (h : readIxU64 { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } off err b.sPre = .ok v s') :
    s' = b.sPre ∧ off.toNat + 8 ≤ ix.size ∧ v = byteArrayReadU64 ix off.toNat :=
  readIxU64_bundle b hOffNW (fun _ _ => rfl) h

@[inline] def dispatch2 (op t0 t1 : UInt8) (h0 h1 : SolanaM Unit)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM Unit :=
  if op == t0 then h0 else if op == t1 then h1 else SolanaM.fail err

@[inline] def dispatch3 (op t0 t1 t2 : UInt8) (h0 h1 h2 : SolanaM Unit)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM Unit :=
  if op == t0 then h0 else if op == t1 then h1 else if op == t2 then h2 else SolanaM.fail err

@[inline] def dispatch4 (op t0 t1 t2 t3 : UInt8) (h0 h1 h2 h3 : SolanaM Unit)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM Unit :=
  if op == t0 then h0 else if op == t1 then h1 else if op == t2 then h2 else
  if op == t3 then h3 else SolanaM.fail err

@[inline] def dispatch5 (op t0 t1 t2 t3 t4 : UInt8) (h0 h1 h2 h3 h4 : SolanaM Unit)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM Unit :=
  if op == t0 then h0 else if op == t1 then h1 else if op == t2 then h2 else
  if op == t3 then h3 else if op == t4 then h4 else SolanaM.fail err

@[inline] def dispatch6 (op t0 t1 t2 t3 t4 t5 : UInt8) (h0 h1 h2 h3 h4 h5 : SolanaM Unit)
    (err : UInt64 := Err.invalidInstructionData) : SolanaM Unit :=
  if op == t0 then h0 else if op == t1 then h1 else if op == t2 then h2 else
  if op == t3 then h3 else if op == t4 then h4 else if op == t5 then h5 else SolanaM.fail err

theorem dispatch2_preserves {P : SvmState → SvmState → Prop}
    {op t0 t1 : UInt8} {h0 h1 : SolanaM Unit} {err : UInt64} {s s' : SvmState}
    (h0Ok : op = t0 → h0 s = .ok () s' → P s s')
    (h1Ok : op = t1 → h1 s = .ok () s' → P s s')
    (h : dispatch2 op t0 t1 h0 h1 err s = .ok () s') : P s s' := by
  unfold dispatch2 at h
  by_cases c0 : op == t0
  · simp only [c0, ↓reduceIte] at h; exact h0Ok (beq_iff_eq.mp c0) h
  · simp only [c0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases c1 : op == t1
    · simp only [c1, ↓reduceIte] at h; exact h1Ok (beq_iff_eq.mp c1) h
    · simp only [c1, Bool.false_eq_true, ↓reduceIte, fail_ok_iff] at h

theorem dispatch3_preserves {P : SvmState → SvmState → Prop}
    {op t0 t1 t2 : UInt8} {h0 h1 h2 : SolanaM Unit} {err : UInt64} {s s' : SvmState}
    (h0Ok : op = t0 → h0 s = .ok () s' → P s s')
    (h1Ok : op = t1 → h1 s = .ok () s' → P s s')
    (h2Ok : op = t2 → h2 s = .ok () s' → P s s')
    (h : dispatch3 op t0 t1 t2 h0 h1 h2 err s = .ok () s') : P s s' := by
  unfold dispatch3 at h
  by_cases c0 : op == t0
  · simp only [c0, ↓reduceIte] at h; exact h0Ok (beq_iff_eq.mp c0) h
  · simp only [c0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases c1 : op == t1
    · simp only [c1, ↓reduceIte] at h; exact h1Ok (beq_iff_eq.mp c1) h
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c2 : op == t2
      · simp only [c2, ↓reduceIte] at h; exact h2Ok (beq_iff_eq.mp c2) h
      · simp only [c2, Bool.false_eq_true, ↓reduceIte, fail_ok_iff] at h

theorem dispatch4_preserves {P : SvmState → SvmState → Prop}
    {op t0 t1 t2 t3 : UInt8} {h0 h1 h2 h3 : SolanaM Unit} {err : UInt64} {s s' : SvmState}
    (h0Ok : op = t0 → h0 s = .ok () s' → P s s')
    (h1Ok : op = t1 → h1 s = .ok () s' → P s s')
    (h2Ok : op = t2 → h2 s = .ok () s' → P s s')
    (h3Ok : op = t3 → h3 s = .ok () s' → P s s')
    (h : dispatch4 op t0 t1 t2 t3 h0 h1 h2 h3 err s = .ok () s') : P s s' := by
  unfold dispatch4 at h
  by_cases c0 : op == t0
  · simp only [c0, ↓reduceIte] at h; exact h0Ok (beq_iff_eq.mp c0) h
  · simp only [c0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases c1 : op == t1
    · simp only [c1, ↓reduceIte] at h; exact h1Ok (beq_iff_eq.mp c1) h
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c2 : op == t2
      · simp only [c2, ↓reduceIte] at h; exact h2Ok (beq_iff_eq.mp c2) h
      · simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases c3 : op == t3
        · simp only [c3, ↓reduceIte] at h; exact h3Ok (beq_iff_eq.mp c3) h
        · simp only [c3, Bool.false_eq_true, ↓reduceIte, fail_ok_iff] at h

theorem dispatch4_arm0 {t0 t1 t2 t3 : UInt8} {h0 h1 h2 h3 : SolanaM Unit} {err : UInt64}
    {s s' : SvmState} (h : dispatch4 t0 t0 t1 t2 t3 h0 h1 h2 h3 err s = .ok () s') :
    h0 s = .ok () s' := by
  unfold dispatch4 at h; simp only [beq_self_eq_true, ↓reduceIte] at h; exact h

theorem dispatch4_arm1 {t0 t1 t2 t3 : UInt8} {h0 h1 h2 h3 : SolanaM Unit} {err : UInt64}
    {s s' : SvmState} (hne0 : t1 ≠ t0)
    (h : dispatch4 t1 t0 t1 t2 t3 h0 h1 h2 h3 err s = .ok () s') :
    h1 s = .ok () s' := by
  unfold dispatch4 at h; simp only [beq_iff_eq, hne0, ↓reduceIte] at h; exact h

theorem dispatch4_arm2 {t0 t1 t2 t3 : UInt8} {h0 h1 h2 h3 : SolanaM Unit} {err : UInt64}
    {s s' : SvmState} (hne0 : t2 ≠ t0) (hne1 : t2 ≠ t1)
    (h : dispatch4 t2 t0 t1 t2 t3 h0 h1 h2 h3 err s = .ok () s') :
    h2 s = .ok () s' := by
  unfold dispatch4 at h; simp only [beq_iff_eq, hne0, hne1, ↓reduceIte] at h; exact h

theorem dispatch4_arm3 {t0 t1 t2 t3 : UInt8} {h0 h1 h2 h3 : SolanaM Unit} {err : UInt64}
    {s s' : SvmState} (hne0 : t3 ≠ t0) (hne1 : t3 ≠ t1) (hne2 : t3 ≠ t2)
    (h : dispatch4 t3 t0 t1 t2 t3 h0 h1 h2 h3 err s = .ok () s') :
    h3 s = .ok () s' := by
  unfold dispatch4 at h; simp only [beq_iff_eq, hne0, hne1, hne2, ↓reduceIte] at h; exact h

theorem dispatch5_preserves {P : SvmState → SvmState → Prop}
    {op t0 t1 t2 t3 t4 : UInt8} {h0 h1 h2 h3 h4 : SolanaM Unit} {err : UInt64} {s s' : SvmState}
    (h0Ok : op = t0 → h0 s = .ok () s' → P s s')
    (h1Ok : op = t1 → h1 s = .ok () s' → P s s')
    (h2Ok : op = t2 → h2 s = .ok () s' → P s s')
    (h3Ok : op = t3 → h3 s = .ok () s' → P s s')
    (h4Ok : op = t4 → h4 s = .ok () s' → P s s')
    (h : dispatch5 op t0 t1 t2 t3 t4 h0 h1 h2 h3 h4 err s = .ok () s') : P s s' := by
  unfold dispatch5 at h
  by_cases c0 : op == t0
  · simp only [c0, ↓reduceIte] at h; exact h0Ok (beq_iff_eq.mp c0) h
  · simp only [c0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases c1 : op == t1
    · simp only [c1, ↓reduceIte] at h; exact h1Ok (beq_iff_eq.mp c1) h
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c2 : op == t2
      · simp only [c2, ↓reduceIte] at h; exact h2Ok (beq_iff_eq.mp c2) h
      · simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases c3 : op == t3
        · simp only [c3, ↓reduceIte] at h; exact h3Ok (beq_iff_eq.mp c3) h
        · simp only [c3, Bool.false_eq_true, ↓reduceIte] at h
          by_cases c4 : op == t4
          · simp only [c4, ↓reduceIte] at h; exact h4Ok (beq_iff_eq.mp c4) h
          · simp only [c4, Bool.false_eq_true, ↓reduceIte, fail_ok_iff] at h

theorem dispatch6_preserves {P : SvmState → SvmState → Prop}
    {op t0 t1 t2 t3 t4 t5 : UInt8} {h0 h1 h2 h3 h4 h5 : SolanaM Unit} {err : UInt64} {s s' : SvmState}
    (h0Ok : op = t0 → h0 s = .ok () s' → P s s')
    (h1Ok : op = t1 → h1 s = .ok () s' → P s s')
    (h2Ok : op = t2 → h2 s = .ok () s' → P s s')
    (h3Ok : op = t3 → h3 s = .ok () s' → P s s')
    (h4Ok : op = t4 → h4 s = .ok () s' → P s s')
    (h5Ok : op = t5 → h5 s = .ok () s' → P s s')
    (h : dispatch6 op t0 t1 t2 t3 t4 t5 h0 h1 h2 h3 h4 h5 err s = .ok () s') : P s s' := by
  unfold dispatch6 at h
  by_cases c0 : op == t0
  · simp only [c0, ↓reduceIte] at h; exact h0Ok (beq_iff_eq.mp c0) h
  · simp only [c0, Bool.false_eq_true, ↓reduceIte] at h
    by_cases c1 : op == t1
    · simp only [c1, ↓reduceIte] at h; exact h1Ok (beq_iff_eq.mp c1) h
    · simp only [c1, Bool.false_eq_true, ↓reduceIte] at h
      by_cases c2 : op == t2
      · simp only [c2, ↓reduceIte] at h; exact h2Ok (beq_iff_eq.mp c2) h
      · simp only [c2, Bool.false_eq_true, ↓reduceIte] at h
        by_cases c3 : op == t3
        · simp only [c3, ↓reduceIte] at h; exact h3Ok (beq_iff_eq.mp c3) h
        · simp only [c3, Bool.false_eq_true, ↓reduceIte] at h
          by_cases c4 : op == t4
          · simp only [c4, ↓reduceIte] at h; exact h4Ok (beq_iff_eq.mp c4) h
          · simp only [c4, Bool.false_eq_true, ↓reduceIte] at h
            by_cases c5 : op == t5
            · simp only [c5, ↓reduceIte] at h; exact h5Ok (beq_iff_eq.mp c5) h
            · simp only [c5, Bool.false_eq_true, ↓reduceIte, fail_ok_iff] at h

/-- Declarative zero-overhead `svm_dispatch op with | 0 => ... | 1 => ...` macro. -/
syntax svmDispatchArm := optional("|") term:arg "=>" term
syntax (name := svmDispatchTerm) "svm_dispatch " term " with " (colGt svmDispatchArm)+ : term

macro_rules
  | `(svm_dispatch $op with $arms:svmDispatchArm*) => do
    let mut pairs : List (Lean.Term × Lean.Term) := []
    for a in arms do
      match a with
      | `(svmDispatchArm| $[|]? $t => $h) => pairs := pairs ++ [(t, h)]
      | _ => Lean.Macro.throwUnsupported
    match pairs with
    | [(t0, h0), (t1, h1)] => `(LeanSVM.Verify.dispatch2 $op $t0 $t1 $h0 $h1)
    | [(t0, h0), (t1, h1), (t2, h2)] => `(LeanSVM.Verify.dispatch3 $op $t0 $t1 $t2 $h0 $h1 $h2)
    | [(t0, h0), (t1, h1), (t2, h2), (t3, h3)] => `(LeanSVM.Verify.dispatch4 $op $t0 $t1 $t2 $t3 $h0 $h1 $h2 $h3)
    | [(t0, h0), (t1, h1), (t2, h2), (t3, h3), (t4, h4)] =>
      `(LeanSVM.Verify.dispatch5 $op $t0 $t1 $t2 $t3 $t4 $h0 $h1 $h2 $h3 $h4)
    | [(t0, h0), (t1, h1), (t2, h2), (t3, h3), (t4, h4), (t5, h5)] =>
      `(LeanSVM.Verify.dispatch6 $op $t0 $t1 $t2 $t3 $t4 $t5 $h0 $h1 $h2 $h3 $h4 $h5)
    | ps =>
      let mut acc ← `(LeanSVM.SolanaM.fail LeanSVM.Err.invalidInstructionData)
      for (t, h) in ps.reverse do
        acc ← `(if $op == $t then $h else $acc)
      pure acc

/-- Exact `Nat` increment for a bounded `UInt64` loop counter (`idx < bound`). -/
theorem u64_succ_toNat {x bound : UInt64} (h : x < bound) :
    (x + 1).toNat = x.toNat + 1 := by
  have hlt := UInt64.lt_iff_toNat_lt.mp h
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hlt64 : x.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hlt bound.toNat_lt
  rw [u64_add_toNat_noWrap (by omega), h1]

/-- Lift `i < bound.toNat` to `UInt64.ofNat i < bound`. -/
theorem u64_ofNat_lt_of_lt {i : Nat} {bound : UInt64} (h : i < bound.toNat) :
    UInt64.ofNat i < bound := by
  apply UInt64.lt_iff_toNat_lt.mpr
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h bound.toNat_lt)]
  exact h

/-- Successor identity `UInt64.ofNat (i + 1) = UInt64.ofNat i + 1` for `i < bound.toNat`. -/
theorem u64_ofNat_succ_eq {i : Nat} {bound : UInt64} (h : i < bound.toNat) :
    UInt64.ofNat (i + 1) = UInt64.ofNat i + 1 := by
  have hLt := u64_ofNat_lt_of_lt h
  apply UInt64.toNat_inj.mp
  have hLt64 : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt h bound.toNat_lt
  rw [u64_succ_toNat hLt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans h bound.toNat_lt)]

/-- Byte-free `Nat` arithmetic spec for `checkedAdd64`. -/
theorem checkedAdd64_toNat {a b r : UInt64} {s s' : SvmState}
    (h : checkedAdd64 a b s = .ok r s') :
    s' = s ∧ a.toNat + b.toNat < 2 ^ 64 ∧ r = a + b ∧ r.toNat = a.toNat + b.toNat := by
  obtain ⟨hnw, hr, hNat, hs⟩ := (checkedAdd64_ok_iff a b r s s').mp h
  exact ⟨hs, hnw, hr, hNat⟩

/-- Invariant rule for tail-recursive ascending `UInt64` loops (`idx = 0 .. count - 1`). -/
theorem u64CountLoop_inv {α : Type} (count : UInt64)
    (loop : UInt64 → α → SolanaM α) (Inv : Nat → α → SvmState → Prop)
    (hBase : ∀ (i : Nat) (a : α) (s : SvmState) (r : α) (s' : SvmState),
      count.toNat ≤ i → i ≤ count.toNat → Inv i a s → loop (UInt64.ofNat i) a s = .ok r s' → r = a ∧ s' = s)
    (hStep : ∀ (i : Nat) (a : α) (s : SvmState) (r : α) (s' : SvmState),
      i < count.toNat → Inv i a s → loop (UInt64.ofNat i) a s = .ok r s' →
      ∃ a1 s1, Inv (i + 1) a1 s1 ∧ loop (UInt64.ofNat (i + 1)) a1 s1 = .ok r s')
    {init : α} {s : SvmState} {res : α} {s' : SvmState}
    (hInit : Inv 0 init s) (hOk : loop 0 init s = .ok res s') :
    Inv count.toNat res s' :=
  boundedLoop_preserves_inv count.toNat (fun i a => loop (UInt64.ofNat i) a)
    (fun i a st => i ≤ count.toNat ∧ Inv i a st)
    (fun r st => Inv count.toNat r st)
    (fun i a st r st' hGe ⟨hLe, hI⟩ hL => by
      have hEq : i = count.toNat := Nat.le_antisymm hLe hGe
      subst hEq
      rcases hBase count.toNat a st r st' (Nat.le_refl _) (Nat.le_refl _) hI hL with ⟨rfl, rfl⟩
      exact hI)
    (fun i a st r st' hLt ⟨_, hI⟩ hL => by
      rcases hStep i a st r st' hLt hI hL with ⟨a1, s1, hI1, hL1⟩
      exact Or.inr ⟨a1, s1, ⟨hLt, hI1⟩, hL1⟩)
    0 init s res s' ⟨Nat.zero_le _, hInit⟩ hOk

/-- Functional `List.foldl` equivalence for pure ascending `UInt64` loops (`idx = 0 .. count - 1`). -/
theorem u64CountLoop_pure_fold {α : Type} (count : UInt64)
    (loop : UInt64 → α → SolanaM α) (step : UInt64 → α → α)
    (hBase : ∀ (a : α) (s : SvmState) (r : α) (s' : SvmState),
      loop count a s = .ok r s' → r = a ∧ s' = s)
    (hStep : ∀ (idx : UInt64) (a : α) (s : SvmState) (r : α) (s' : SvmState),
      idx < count → loop idx a s = .ok r s' →
      loop (idx + 1) (step idx a) s = .ok r s')
    {init : α} {s : SvmState} {res : α} {s' : SvmState}
    (hOk : loop 0 init s = .ok res s') :
    s' = s ∧ res = (List.finRange count.toNat).foldl (fun acc j => step (UInt64.ofNat j.val) acc) init := by
  have hInv := u64CountLoop_inv count loop
    (fun k a st => st = s ∧ a = ((List.finRange count.toNat).take k).foldl
      (fun acc j => step (UInt64.ofNat j.val) acc) init)
    (fun i a st r st' hGe hLe ⟨hSt, hAcc⟩ hL => by
      have hEq : i = count.toNat := Nat.le_antisymm hLe hGe
      subst hEq; rw [UInt64.ofNat_toNat] at hL
      exact hBase a st r st' hL)
    (fun i a st r st' hLt ⟨hSt, hAcc⟩ hL => by
      rw [hSt] at hL
      have hiU : UInt64.ofNat i < count := UInt64.lt_iff_toNat_lt.mpr (by
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hLt count.toNat_lt)]; exact hLt)
      have hSucc : UInt64.ofNat (i + 1) = UInt64.ofNat i + 1 := by
        apply UInt64.toNat_inj.mp
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hiN : (UInt64.ofNat i).toNat = i := by
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hLt count.toNat_lt)]
        have hLt64 : i + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hLt count.toNat_lt
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hLt64, u64_add_toNat_noWrap (by omega), hiN, h1]
      refine ⟨step (UInt64.ofNat i) a, s, ⟨rfl, ?_⟩, ?_⟩
      · rw [List.take_succ_eq_append_getElem (by simpa using hLt), List.foldl_append, List.foldl_cons, List.foldl_nil]
        simp [hAcc]
      · rw [hSucc]; exact hStep (UInt64.ofNat i) a s r st' hiU hL)
    ⟨rfl, by simp⟩ hOk
  simpa [List.take_of_length_le (by simp : (List.finRange count.toNat).length ≤ count.toNat)] using hInv

/-- Multi-transaction `ProgramAgaveTrace` lifter for standard top-level programs (`defaultCpiHandler`). -/
theorem programAgaveTrace_preserves_target {progId : Pubkey} {prog : SvmProgram}
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    {Inv : Chain → Prop}
    (hTarget : ∀ c metas signers ix sPost, Inv c →
      AgaveTxBounds c metas signers ix →
      (∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k) →
      prog ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () sPost →
      Inv (commitTx c metas signers sPost))
    (hTick : ∀ c1 c2, Inv c1 → c1.slot.toNat ≤ c2.slot.toNat → c2.accts = c1.accts → Inv c2)
    (hExt : ∀ extProgId c1 c2, Inv c1 → extProgId ≠ progId →
      AgaveExternalIxStep extProgId isOffCurve isProgPda allowedSigners c1 c2 → Inv c2)
    {c0 cN : Chain} (hInit : Inv c0)
    (hTr : ProgramAgaveTrace progId prog isOffCurve isProgPda allowedSigners (fun _ => False) (fun _ => False) c0 cN) :
    Inv cN := by
  refine trace_preserves_inv_of_step hTick hExt ?_ hInit hTr
  intro c metas signers ix hCpi hInv hB _ hKind hSign
  rcases hKind with rfl | hFalse
  · have hSign' : ∀ k ∈ signers, allowedSigners k ∧ ¬ isOffCurve k := fun k hk => by
      rcases hSign k hk with hOk | ⟨hF, _⟩
      · exact hOk
      · exact False.elim hF
    exact executeChainTxn_preserves hInv (fun sPost hOk => hTarget c metas signers ix sPost hInv hB hSign' hOk)
  · exact False.elim hFalse


end LeanSVM.Verify

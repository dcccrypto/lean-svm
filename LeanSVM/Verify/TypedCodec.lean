import Lean
import LeanSVM.Verify.TypedArray

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. `ByteArray` Slice & `TypedStructCodec` (`svm_codec`) -/

/-- Byte slice `[off, off + len)` of a `ByteArray`, padded with `0` if out of bounds. -/
def sliceBytes (ba : ByteArray) (off len : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := len) fun i => byteArrayRead ba (off + i.val))

theorem byteArrayRead_sliceBytes (ba : ByteArray) (off len i : Nat) (hi : i < len) :
    byteArrayRead (sliceBytes ba off len) i = byteArrayRead ba (off + i) := by
  have hsz : (sliceBytes ba off len).size = len := by
    unfold sliceBytes; simp [ByteArray.size]
  have hDef : byteArrayRead (sliceBytes ba off len) i =
      if h : i < (sliceBytes ba off len).size then (sliceBytes ba off len)[i] else 0 := rfl
  rw [hDef]
  simp only [hsz, hi, ↓reduceDIte]
  unfold sliceBytes
  change (Array.ofFn (n := len) fun j => byteArrayRead ba (off + j.val))[i]'(by simp [hi]) = _
  simp

theorem rb_u8_of_mem {ba : ByteArray} {s : SvmState} {p sz off : UInt64}
    (hMem : ∀ k : Nat, k < sz.toNat → byteArrayRead ba k = s.mem (p + UInt64.ofNat k))
    (hFit : off.toNat + 1 ≤ sz.toNat) :
    byteArrayRead ba off.toNat = s.readU8 (p + off) := by
  rw [hMem off.toNat (by omega), UInt64.ofNat_toNat]; rfl

theorem rb_u16_of_mem {ba : ByteArray} {s : SvmState} {p sz off : UInt64}
    (hMem : ∀ k : Nat, k < sz.toNat → byteArrayRead ba k = s.mem (p + UInt64.ofNat k))
    (hv : SpanValid p sz) (hFit : off.toNat + 2 ≤ sz.toNat) :
    byteArrayReadU16 ba off.toNat = s.readU16 (p + off) := by
  have hEq : byteArrayReadU16 ba off.toNat = byteArrayReadU16 (readByteArray s p sz.toNat) off.toNat :=
    byteArrayReadU16_eq_of_bytes fun i hi => by
      rw [hMem _ (by omega), byteArrayRead_readByteArray s p sz.toNat _ (by omega)]
  rw [hEq, byteArrayReadU16_readByteArray s p sz.toNat off.toNat hFit hv.2, UInt64.ofNat_toNat]

theorem rb_u32_of_mem {ba : ByteArray} {s : SvmState} {p sz off : UInt64}
    (hMem : ∀ k : Nat, k < sz.toNat → byteArrayRead ba k = s.mem (p + UInt64.ofNat k))
    (hv : SpanValid p sz) (hFit : off.toNat + 4 ≤ sz.toNat) :
    byteArrayReadU32 ba off.toNat = s.readU32 (p + off) := by
  have hEq : byteArrayReadU32 ba off.toNat = byteArrayReadU32 (readByteArray s p sz.toNat) off.toNat :=
    byteArrayReadU32_eq_of_bytes fun i hi => by
      rw [hMem _ (by omega), byteArrayRead_readByteArray s p sz.toNat _ (by omega)]
  rw [hEq, byteArrayReadU32_readByteArray s p sz.toNat off.toNat hFit hv.2, UInt64.ofNat_toNat]

theorem rb_u64_of_mem {ba : ByteArray} {s : SvmState} {p sz off : UInt64}
    (hMem : ∀ k : Nat, k < sz.toNat → byteArrayRead ba k = s.mem (p + UInt64.ofNat k))
    (hv : SpanValid p sz) (hFit : off.toNat + 8 ≤ sz.toNat) :
    byteArrayReadU64 ba off.toNat = s.readU64 (p + off) := by
  have hEq : byteArrayReadU64 ba off.toNat = byteArrayReadU64 (readByteArray s p sz.toNat) off.toNat :=
    byteArrayReadU64_eq_of_bytes fun i hi => by
      rw [hMem _ (by omega), byteArrayRead_readByteArray s p sz.toNat _ (by omega)]
  have hNW : p.toNat + off.toNat + 8 ≤ 2 ^ 64 := by have := hv.2; omega
  rw [hEq, byteArrayReadU64_readByteArray s p sz.toNat off.toNat hFit hNW, UInt64.ofNat_toNat]

theorem rb_pubkey_of_mem {ba : ByteArray} {s : SvmState} {p sz off : UInt64}
    (hMem : ∀ k : Nat, k < sz.toNat → byteArrayRead ba k = s.mem (p + UInt64.ofNat k))
    (hv : SpanValid p sz) (hFit : off.toNat + 32 ≤ sz.toNat) :
    byteArrayReadPubkey ba off.toNat = readPubkey s (p + off) := by
  have hEq : byteArrayReadPubkey ba off.toNat = byteArrayReadPubkey (readByteArray s p sz.toNat) off.toNat :=
    byteArrayReadPubkey_eq_of_bytes fun i hi => by
      rw [hMem _ (by omega), byteArrayRead_readByteArray s p sz.toNat _ (by omega)]
  rw [hEq, byteArrayReadPubkey_readByteArray s p sz.toNat off.toNat hFit hv.2, UInt64.ofNat_toNat]

/-- Uniform pure-record codec for any `svm_struct`-generated struct `α`. -/
structure TypedStructCodec (α : Type) where
  size         : UInt64
  read         : SvmState → Ptr → α
  readBytes    : ByteArray → α
  read_local   : ∀ {s1 s2 : SvmState} {base : Ptr},
    SpanValid base size → AccMemUnchanged s1 s2 base size → read s2 base = read s1 base
  readBytes_eq : ∀ {ba : ByteArray} {s : SvmState} {p : Ptr},
    SpanValid p size →
    (∀ k : Nat, k < size.toNat → byteArrayRead ba k = s.mem (p + UInt64.ofNat k)) →
    readBytes ba = read s p

section CodecMacro
open Lean in
/-- Construct a `TypedStructCodec S` in one word from any `svm_struct S`. -/
macro "svm_codec " s:ident : term => do
  let n := s.getId
  let sz := mkIdent (n ++ `size)
  let rd := mkIdent (n ++ `read)
  let rb := mkIdent (n ++ `readBytes)
  let ag := mkIdent (n ++ `read_eq_of_mem_agree)
  `({ size := $sz
      read := $rd
      readBytes := $rb
      read_local := fun hv hAg => $ag hv hAg
      readBytes_eq := fun {ba st p} hv hMem => by
        unfold $rb $rd
        simp (discharger := decide) only
          [LeanSVM.Verify.rb_u8_of_mem hMem,
           LeanSVM.Verify.rb_u16_of_mem hMem hv,
           LeanSVM.Verify.rb_u32_of_mem hMem hv,
           LeanSVM.Verify.rb_u64_of_mem hMem hv,
           LeanSVM.Verify.rb_pubkey_of_mem hMem hv] })
end CodecMacro

namespace TypedStructCodec

theorem read_eq_of_memStackOr {α : Type} (c : TypedStructCodec α)
    {s1 s2 : SvmState} {base : Ptr} (hv : SpanValid base c.size)
    {W : Ptr → Prop} (hMem : MemStackOr s1 s2 W) (hDisj : ∀ x, inSpan base c.size x → ¬ W x) :
    c.read s2 base = c.read s1 base :=
  c.read_local hv (hMem.accMemUnchanged hv hDisj)

theorem read_eq_of_structMemWrites {α : Type} (c : TypedStructCodec α)
    {s1 s2 : SvmState} {base otherBase otherSz : Ptr} {allowed : List FieldSpan}
    (hv : SpanValid base c.size) (hvO : SpanValid otherBase otherSz)
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ otherSz.toNat)
    (hDisj : spansDisjoint base c.size otherBase otherSz)
    (hW : StructMemWrites otherBase allowed s1 s2) :
    c.read s2 base = c.read s1 base :=
  c.read_local hv (accUnch_of_structWrites_disj hv hvO hFit hDisj hW)

end TypedStructCodec

/-! ### 2. `TypedStructArray`: Header `svm_struct` + Trailing `N`-Slot `svm_struct` Array -/

private theorem spansDisjoint_mono_left {a s1 s1' b s2 : UInt64}
    (h : s1.toNat ≤ s1'.toNat) (hd : spansDisjoint a s1' b s2) :
    spansDisjoint a s1 b s2 := by
  unfold spansDisjoint at hd ⊢
  rcases hd with h1 | h2
  · left; omega
  · right; exact h2

private theorem spansDisjoint_mono_right {a s1 b s2 s2' : UInt64}
    (h : s2.toNat ≤ s2'.toNat) (hd : spansDisjoint a s1 b s2') :
    spansDisjoint a s1 b s2 :=
  spansDisjoint_symm (spansDisjoint_mono_left h (spansDisjoint_symm hd))

/-- Combined layout of a leading header `svm_struct H` followed immediately by a fixed-stride
    `count`-slot array of `svm_struct E` records inside one Solana account buffer. -/
structure TypedStructArray (H E : Type) where
  hdr      : TypedStructCodec H
  elem     : TypedStructCodec E
  stride   : UInt64
  count    : UInt64
  hElemFit : elem.size.toNat ≤ stride.toNat
  hTotNW   : hdr.size.toNat + count.toNat * stride.toNat < 2 ^ 64

namespace TypedStructArray

section Ops
variable {H E : Type} (sa : TypedStructArray H E)

/-- Exact total byte size (`hdr.size + count * stride`) of the combined account layout. -/
def totalSize : UInt64 := sa.hdr.size + sa.count * sa.stride

theorem totalSize_toNat :
    sa.totalSize.toNat = sa.hdr.size.toNat + sa.count.toNat * sa.stride.toNat := by
  have hnw := sa.hTotNW
  have hMul : (sa.count * sa.stride).toNat = sa.count.toNat * sa.stride.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  unfold totalSize
  rw [u64_add_toNat_noWrap (by rw [hMul]; exact hnw), hMul]

def arrBase (base : Ptr) : Ptr := base + sa.hdr.size
def slotPtr (base idx : Ptr) : Ptr := arraySlotPtr base sa.hdr.size sa.stride idx
def slotOffNat (idx : Nat) : Nat := sa.hdr.size.toNat + idx * sa.stride.toNat

def readHdr (s : SvmState) (base : Ptr) : H := sa.hdr.read s base
def readSlot (s : SvmState) (base idx : Ptr) : E := sa.elem.read s (sa.slotPtr base idx)
def slotView (s : SvmState) (base : Ptr) : ArrayView E sa.count.toNat :=
  arrayView s (sa.arrBase base) sa.count.toNat sa.stride sa.elem.read
def slotList (s : SvmState) (base : Ptr) : List E :=
  arraySnapshot s (sa.arrBase base) sa.count.toNat sa.stride sa.elem.read

def readHdrBytes (ba : ByteArray) : H := sa.hdr.readBytes ba
def readSlotBytes (ba : ByteArray) (idx : Nat) : E :=
  sa.elem.readBytes (sliceBytes ba (sa.slotOffNat idx) sa.elem.size.toNat)
def slotListBytes (ba : ByteArray) : List E :=
  List.ofFn (fun i : Fin sa.count.toNat => sa.readSlotBytes ba i.val)

theorem slotListBytes_length (ba : ByteArray) :
    (sa.slotListBytes ba).length = sa.count.toNat := by
  unfold slotListBytes; simp

theorem slotListBytes_getElem (ba : ByteArray) {i : Nat} (hi : i < sa.count.toNat) :
    (sa.slotListBytes ba)[i]'(by rw [sa.slotListBytes_length]; exact hi) = sa.readSlotBytes ba i := by
  unfold slotListBytes; simp

def frame (base : Ptr) : Prop := ArraySlotFrame base sa.hdr.size sa.stride sa.count

theorem frame_of_spanValid {base : Ptr} (hv : SpanValid base sa.totalSize) : sa.frame base :=
  ⟨hv.1, by have h := hv.2; rw [sa.totalSize_toNat] at h; omega⟩

theorem tailFrame {base : Ptr} (hf : sa.frame base) :
    ArraySlotFrame (sa.arrBase base) 0 sa.stride sa.count :=
  hf.tailFrame

theorem slotPtr_eq_slotAddr (base idx : Ptr) :
    sa.slotPtr base idx = slotAddr (sa.arrBase base) idx sa.stride := by
  unfold slotPtr arrBase arraySlotPtr slotAddr; rfl

theorem hdr_spanValid {base : Ptr} (hf : sa.frame base) : SpanValid base sa.hdr.size :=
  hf.hdr_spanValid

theorem slot_spanValid_stride {base idx : Ptr} (hf : sa.frame base) (hi : idx.toNat < sa.count.toNat) :
    SpanValid (sa.slotPtr base idx) sa.stride :=
  hf.arraySlot_spanValid hi

theorem slot_spanValid {base idx : Ptr} (hf : sa.frame base) (hi : idx.toNat < sa.count.toNat) :
    SpanValid (sa.slotPtr base idx) sa.elem.size :=
  have hs := hf.arraySlot_spanValid hi
  ⟨hs.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left sa.hElemFit _) hs.2⟩

theorem elem_local {s1 s2 : SvmState} {p : Ptr}
    (hv : SpanValid p sa.stride) (hEq : memEqRange s1.mem s2.mem p sa.stride) :
    sa.elem.read s1 p = sa.elem.read s2 p := by
  have hvE : SpanValid p sa.elem.size := ⟨hv.1, Nat.lt_of_le_of_lt (Nat.add_le_add_left sa.hElemFit _) hv.2⟩
  have hSub := memEqRange_sub hEq (Nat.le_refl _) (Nat.add_le_add_left sa.hElemFit _)
  exact (sa.elem.read_local hvE hSub).symm

/-- Automatic disjointness between the full header and slot `idx < count`. -/
theorem hdr_disj_slot {base idx : Ptr} (hf : sa.frame base) (hi : idx.toNat < sa.count.toNat) :
    spansDisjoint base sa.hdr.size (sa.slotPtr base idx) sa.stride :=
  hf.arraySlot_disj_hdr hi

/-- Automatic disjointness between any header field `[base + fOff, +fSz)` and slot `idx < count`. -/
theorem hdrField_disj_slot {base fOff fSz idx : Ptr} (hf : sa.frame base)
    (hFit : fOff.toNat + fSz.toNat ≤ sa.hdr.size.toNat) (hi : idx.toNat < sa.count.toNat) :
    spansDisjoint (base + fOff) fSz (sa.slotPtr base idx) sa.stride :=
  spansDisjoint_sub_left hf.hdr_spanValid hFit (sa.hdr_disj_slot hf hi)

/-- Automatic disjointness between distinct slots `i ≠ j` (`i, j < count`). -/
theorem slot_disj_other {base i j : Ptr} (hf : sa.frame base)
    (hi : i.toNat < sa.count.toNat) (hj : j.toNat < sa.count.toNat) (hne : i ≠ j) :
    spansDisjoint (sa.slotPtr base i) sa.stride (sa.slotPtr base j) sa.stride :=
  hf.arraySlot_disj_other hi hj hne

/-- **1-line `header_read_after_slot_write`**: any `StructMemWrites` inside slot `idx < count`
    preserves `sa.readHdr` completely. -/
theorem header_read_after_slot_write {base idx : Ptr} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hi : idx.toNat < sa.count.toNat)
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.stride.toNat)
    (hW : StructMemWrites (sa.slotPtr base idx) allowed s1 s2) :
    sa.readHdr s2 base = sa.readHdr s1 base :=
  sa.hdr.read_local hf.hdr_spanValid (hf.arraySlot_write_preserves_hdr_struct hi hW hFit)

theorem header_read_after_slot_memStackOr {base idx : Ptr} {s1 s2 : SvmState}
    (hf : sa.frame base) (hi : idx.toNat < sa.count.toNat)
    (hMem : MemStackOr s1 s2 (inSpan (sa.slotPtr base idx) sa.stride)) :
    sa.readHdr s2 base = sa.readHdr s1 base :=
  sa.hdr.read_local hf.hdr_spanValid (hf.arraySlot_write_preserves_hdr hi hMem)

/-- **1-line `slot_read_after_header_write`**: any `StructMemWrites` inside header `[base, base + hdr.size)`
    preserves every slot `idx < count`. -/
theorem slot_read_after_header_write {base idx : Ptr} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hi : idx.toNat < sa.count.toNat)
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.hdr.size.toNat)
    (hW : StructMemWrites base allowed s1 s2) :
    sa.readSlot s2 base idx = sa.readSlot s1 base idx :=
  sa.elem.read_eq_of_structMemWrites (sa.slot_spanValid hf hi) hf.hdr_spanValid hFit
    (spansDisjoint_symm (spansDisjoint_mono_right sa.hElemFit (sa.hdr_disj_slot hf hi))) hW

theorem slotView_after_header_write {base : Ptr} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.hdr.size.toNat)
    (hW : StructMemWrites base allowed s1 s2) :
    sa.slotView s2 base = sa.slotView s1 base := by
  funext j
  have hj : (UInt64.ofNat j.val).toNat < sa.count.toNat := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans j.isLt sa.count.toNat_lt)]; exact j.isLt
  unfold slotView arrayView
  change sa.readSlot s2 base (UInt64.ofNat j.val) = sa.readSlot s1 base (UInt64.ofNat j.val)
  exact sa.slot_read_after_header_write hf hj hFit hW

theorem slotList_after_header_write {base : Ptr} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.hdr.size.toNat)
    (hW : StructMemWrites base allowed s1 s2) :
    sa.slotList s2 base = sa.slotList s1 base := by
  unfold slotList arraySnapshot
  change List.ofFn (sa.slotView s2 base) = List.ofFn (sa.slotView s1 base)
  rw [sa.slotView_after_header_write hf hFit hW]

/-- Any `StructMemWrites` inside slot `i < count` preserves every other slot `j ≠ i`. -/
theorem slot_read_after_other_slot_write {base i j : Ptr} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hi : i.toNat < sa.count.toNat) (hj : j.toNat < sa.count.toNat) (hne : i ≠ j)
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.stride.toNat)
    (hW : StructMemWrites (sa.slotPtr base i) allowed s1 s2) :
    sa.readSlot s2 base j = sa.readSlot s1 base j :=
  sa.elem.read_eq_of_structMemWrites (sa.slot_spanValid hf hj) (sa.slot_spanValid_stride hf hi) hFit
    (spansDisjoint_symm (spansDisjoint_mono_right sa.hElemFit (sa.slot_disj_other hf hi hj hne))) hW

theorem slotView_after_slot_write {base : Ptr} {i : Nat} (hi : i < sa.count.toNat)
    {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.stride.toNat)
    (hW : StructMemWrites (sa.slotPtr base (UInt64.ofNat i)) allowed s1 s2) :
    sa.slotView s2 base = (sa.slotView s1 base).set ⟨i, hi⟩ (sa.readSlot s2 base (UInt64.ofNat i)) := by
  funext j
  unfold slotView arrayView ArrayView.set
  rw [← sa.slotPtr_eq_slotAddr]
  by_cases heq : j = ⟨i, hi⟩
  · subst heq; simp [readSlot]
  · have hneN : j.val ≠ i := fun h => heq (Fin.ext h)
    have hiU : (UInt64.ofNat i).toNat < sa.count.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hi sa.count.toNat_lt)]; exact hi
    have hjU : (UInt64.ofNat j.val).toNat < sa.count.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans j.isLt sa.count.toNat_lt)]; exact j.isLt
    have hneU : UInt64.ofNat i ≠ UInt64.ofNat j.val := fun hEq => hneN (by
      have := congrArg UInt64.toNat hEq
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hi sa.count.toNat_lt),
          UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans j.isLt sa.count.toNat_lt)] at this
      exact this.symm)
    simp only [heq, ↓reduceIte]
    exact sa.slot_read_after_other_slot_write hf hiU hjU hneU hFit hW

theorem slotList_after_slot_write {base : Ptr} {i : Nat} (hi : i < sa.count.toNat)
    {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.stride.toNat)
    (hW : StructMemWrites (sa.slotPtr base (UInt64.ofNat i)) allowed s1 s2) :
    sa.slotList s2 base = (sa.slotList s1 base).set i (sa.readSlot s2 base (UInt64.ofNat i)) := by
  apply List.ext_getElem
  · simp [slotList, arraySnapshot_length]
  · intro j hj1 hj2
    have hj : j < sa.count.toNat := by simpa [slotList, arraySnapshot_length] using hj1
    have hj2' : j < ((arraySnapshot s1 (sa.arrBase base) sa.count.toNat sa.stride sa.elem.read).set i
        (sa.readSlot s2 base (UInt64.ofNat i))).length := by
      simpa [slotList, arraySnapshot_length] using hj2
    change (arraySnapshot s2 (sa.arrBase base) sa.count.toNat sa.stride sa.elem.read)[j]'(by
        rw [arraySnapshot_length]; exact hj) =
      ((arraySnapshot s1 (sa.arrBase base) sa.count.toNat sa.stride sa.elem.read).set i
        (sa.readSlot s2 base (UInt64.ofNat i)))[j]'hj2'
    rw [arraySnapshot_getElem _ _ _ _ _ hj, List.getElem_set]
    have hView := congrFun (sa.slotView_after_slot_write hi hf hFit hW) ⟨j, hj⟩
    unfold slotView ArrayView.set at hView
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, arrayView] at hView ⊢
      exact hView
    · simp only [hij, ↓reduceIte]
      have hne : (⟨j, hj⟩ : Fin sa.count.toNat) ≠ ⟨i, hi⟩ := fun h => hij (Fin.mk.inj h).symm
      simp only [hne, ↓reduceIte, arrayView] at hView
      rw [arraySnapshot_getElem _ _ _ _ _ hj]
      exact hView

theorem memStackOr_of_hdrWrite {base : Ptr} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.hdr.size.toNat)
    (hW : StructMemWrites base allowed s1 s2) :
    MemStackOr s1 s2 (inSpan base sa.totalSize) := by
  have hnw := hf.noWrap
  have hTot := sa.totalSize_toNat
  refine hW.to_memStackOr.weaken fun x hx => ?_
  rcases hx with ⟨g, hg, hxg⟩
  have hSub := hf.hdr_spanValid.inSpan_sub (hFit g hg) hxg
  unfold inSpan at hSub ⊢; rw [hTot]; exact ⟨hSub.1, by omega⟩

theorem memStackOr_of_slotWrite {base idx : Ptr} {allowed : List FieldSpan} {s1 s2 : SvmState}
    (hf : sa.frame base) (hi : idx.toNat < sa.count.toNat)
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sa.stride.toNat)
    (hW : StructMemWrites (sa.slotPtr base idx) allowed s1 s2) :
    MemStackOr s1 s2 (inSpan base sa.totalSize) := by
  have hSlot := hf.structWrites_in_slot hi hW hFit
  have hBH : (sa.arrBase base).toNat = base.toNat + sa.hdr.size.toNat := by
    have := hf.noWrap; unfold arrBase; exact u64_add_toNat_noWrap (by omega)
  have hTot := sa.totalSize_toNat
  have hMul : (sa.count * sa.stride).toNat = sa.count.toNat * sa.stride.toNat := (sa.tailFrame hf).totalBytes_toNat
  refine hSlot.weaken fun x hx => ?_
  have hxA := (sa.tailFrame hf).inSpan_slotAddr_sub hi (by
    change inSpan (sa.slotPtr base idx) sa.stride x at hx
    rwa [sa.slotPtr_eq_slotAddr] at hx)
  unfold inSpan at hxA ⊢; rw [hBH, hMul] at hxA; rw [hTot]
  exact ⟨by omega, by omega⟩

/-- Byte-free layout write footprint predicate for `TypedStructArray`. -/
@[reducible] def WritesWithinLayout (base : Ptr) (s1 s2 : SvmState) : Prop :=
  MemStackOr s1 s2 (inSpan base sa.totalSize)

/-- Lift a `WritesWithinLayout` frame on slot `i` to `b.inDirtyDataSlots [i.val]`. -/
theorem writesWithinLayout_dirty {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {i : Fin k} (hnd : b.nonDup i = true) (hSz : sa.totalSize.toNat ≤ (b.acct i).data.size)
    {s1 s2 : SvmState} (hMem : sa.WritesWithinLayout (b.dataPtr i.val) s1 s2) :
    MemStackOr s1 s2 (b.inDirtyDataSlots [i.val]) := by
  have hI := b.slot_info hnd
  have hSzI : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  refine hMem.weaken fun x hx => ?_
  refine ⟨i, by simp, hnd, ?_⟩
  unfold inSpan at hx; unfold inSpanNat
  exact ⟨hx.1, by omega⟩

/-- Bridge `sa.elem` directly to `TypedArraySlot E` for `TypedArray` combinators. -/
def toTypedArraySlot (write : Ptr → E → SolanaM Unit)
    (writeFrame : ∀ {p : Ptr} {v : E}, SpanValid p sa.stride → WritesWithin (inSpan p sa.stride) (write p v))
    (writeRead : ∀ {p : Ptr} {v : E} {s s' : SvmState},
      SpanValid p sa.stride → write p v s = .ok () s' → sa.elem.read s' p = v) :
    TypedArraySlot E where
  stride := sa.stride
  decode := sa.elem.read
  write := write
  decodeLocal := fun hv hEq => sa.elem_local hv hEq
  writeFrame := writeFrame
  writeRead := writeRead

private theorem slotPtr_ofNat_toNat {base : Ptr} (hf : sa.frame base) {j : Nat} (hj : j < sa.count.toNat) :
    (sa.slotPtr base (UInt64.ofNat j)).toNat = base.toNat + sa.slotOffNat j := by
  have hjU : (UInt64.ofNat j).toNat = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hj sa.count.toNat_lt)]
  have hp := hf.slotPtr_toNat (idx := UInt64.ofNat j) (by rw [hjU]; exact hj)
  unfold slotPtr slotOffNat; rw [hp, hjU]; omega

private theorem readBytes_slot_of_mem {ba : ByteArray} {s : SvmState} {base : Ptr}
    (hf : sa.frame base) (hMem : ∀ off : Nat, off < sa.totalSize.toNat →
      byteArrayRead ba off = s.mem (base + UInt64.ofNat off))
    {j : Nat} (hj : j < sa.count.toNat) :
    sa.readSlotBytes ba j = sa.readSlot s base (UInt64.ofNat j) := by
  have hjU : (UInt64.ofNat j).toNat = j := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hj sa.count.toNat_lt)]
  have hvJ := sa.slot_spanValid hf (idx := UInt64.ofNat j) (by rw [hjU]; exact hj)
  have hpJ := sa.slotPtr_ofNat_toNat hf hj
  have hStep : (j + 1) * sa.stride.toNat ≤ sa.count.toNat * sa.stride.toNat :=
    Nat.mul_le_mul_right sa.stride.toNat hj
  rw [Nat.add_mul, Nat.one_mul] at hStep
  have hFit : sa.slotOffNat j + sa.elem.size.toNat ≤ sa.totalSize.toNat := by
    rw [sa.totalSize_toNat]; unfold slotOffNat; have := sa.hElemFit; omega
  apply sa.elem.readBytes_eq hvJ
  intro k hk
  rw [byteArrayRead_sliceBytes ba (sa.slotOffNat j) sa.elem.size.toNat k hk, hMem _ (by omega)]
  congr 1
  apply UInt64.toNat_inj.mp
  have h1 := u64_add_ofNat_toNat_noWrap (a := base) (k := sa.slotOffNat j + k)
    (by rw [sa.totalSize_toNat] at hFit; have := hf.noWrap; omega)
  have h2 := u64_add_ofNat_toNat_noWrap (a := sa.slotPtr base (UInt64.ofNat j)) (k := k)
    (by have := hvJ.2; omega)
  rw [h1, h2, hpJ]; omega

/-- Pre-transaction `ByteArray` readback for both header and all array slots in a `TxSlotBundle`. -/
theorem readBytes_pre {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k) {i : Fin k} (hnd : b.nonDup i = true)
    (hSz : sa.totalSize.toNat ≤ (b.acct i).data.size) :
    sa.readHdrBytes (b.acct i).data = sa.readHdr b.sPre (b.dataPtr i.val) ∧
    (∀ j : Nat, j < sa.count.toNat →
      sa.readSlotBytes (b.acct i).data j = sa.readSlot b.sPre (b.dataPtr i.val) (UInt64.ofNat j)) ∧
    sa.slotListBytes (b.acct i).data = sa.slotList b.sPre (b.dataPtr i.val) := by
  have hSv := (b.slot_spanValid hnd).1
  have hSzLt : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hTotLt : sa.totalSize.toNat < 2 ^ 64 := by
    rw [sa.totalSize_toNat]; exact sa.hTotNW
  have hSvTot : SpanValid (b.dataPtr i.val) sa.totalSize :=
    ⟨hSv.1, by have := hSv.2; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; omega⟩
  have hf := sa.frame_of_spanValid hSvTot
  have hI := b.slot_info hnd
  have hMem : ∀ off : Nat, off < sa.totalSize.toNat →
      byteArrayRead (b.acct i).data off = b.sPre.mem (b.dataPtr i.val + UInt64.ofNat off) :=
    fun off hoff => (hI.2.2.2.2.2.2.2.2.2 off (by omega)).symm
  have hHdr : sa.readHdrBytes (b.acct i).data = sa.readHdr b.sPre (b.dataPtr i.val) :=
    sa.hdr.readBytes_eq hf.hdr_spanValid fun off hoff =>
      hMem off (by rw [sa.totalSize_toNat]; omega)
  have hSlots : ∀ j : Nat, j < sa.count.toNat →
      sa.readSlotBytes (b.acct i).data j = sa.readSlot b.sPre (b.dataPtr i.val) (UInt64.ofNat j) :=
    fun j hj => sa.readBytes_slot_of_mem hf hMem hj
  refine ⟨hHdr, hSlots, ?_⟩
  apply List.ext_getElem
  · simp [slotListBytes_length, slotList, arraySnapshot_length]
  · intro j hj1 hj2
    have hj : j < sa.count.toNat := by simpa [slotListBytes_length] using hj1
    rw [sa.slotListBytes_getElem _ hj, hSlots j hj]
    change sa.readSlot b.sPre (b.dataPtr i.val) (UInt64.ofNat j) =
      (arraySnapshot b.sPre (sa.arrBase (b.dataPtr i.val)) sa.count.toNat sa.stride sa.elem.read)[j]'(by
        rw [arraySnapshot_length]; exact hj)
    rw [arraySnapshot_getElem _ _ _ _ _ hj, ← sa.slotPtr_eq_slotAddr]
    rfl

/-- Post-`commitTx` `ByteArray` readback for both header and all array slots in a `TxSlotBundle`. -/
theorem readBytes_commitTx {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {s0 sPost : SvmState} (hs0 : s0.mem = b.sPre.mem) {dirty : List Nat}
    (hFrame : MemStackOr s0 sPost (b.inDirtyDataSlots dirty))
    {i : Fin k} (hnd : b.nonDup i = true) {oldAcct : ChainAcct}
    (hOld : c.accts (b.key i) = some oldAcct)
    (hSz : sa.totalSize.toNat ≤ oldAcct.data.size)
    (hWrt : metaIsWritable metas (b.key i) = true)
    (hLive : oldAcct.lamports ≠ 0) :
    ∃ a', (commitTx c metas signers sPost).accts (b.key i) = some a' ∧
      a'.owner = oldAcct.owner ∧ a'.data.size = oldAcct.data.size ∧ a'.executable = oldAcct.executable ∧
      sa.readHdrBytes a'.data = sa.readHdr sPost (b.dataPtr i.val) ∧
      (∀ j : Nat, j < sa.count.toNat →
        sa.readSlotBytes a'.data j = sa.readSlot sPost (b.dataPtr i.val) (UInt64.ofNat j)) ∧
      sa.slotListBytes a'.data = sa.slotList sPost (b.dataPtr i.val) := by
  obtain ⟨a', hC, hO, hS, hE, hB8, _, _, _, _⟩ :=
    b.commitTx_dirty_readback_of_dataWrites hs0 hFrame hnd hOld hWrt hLive
  have hOr : b.acct i = oldAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hOld]
  have hSv := (b.slot_spanValid hnd).1
  rw [hOr] at hSv
  have hSzLt : oldAcct.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    rw [← hOr]; exact b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hSvTot : SpanValid (b.dataPtr i.val) sa.totalSize :=
    ⟨hSv.1, by have := hSv.2; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; omega⟩
  have hf := sa.frame_of_spanValid hSvTot
  have hMem : ∀ off : Nat, off < sa.totalSize.toNat →
      byteArrayRead a'.data off = sPost.mem (b.dataPtr i.val + UInt64.ofNat off) :=
    fun off hoff => hB8 off (by omega)
  have hHdr : sa.readHdrBytes a'.data = sa.readHdr sPost (b.dataPtr i.val) :=
    sa.hdr.readBytes_eq hf.hdr_spanValid fun off hoff =>
      hMem off (by rw [sa.totalSize_toNat]; omega)
  have hSlots : ∀ j : Nat, j < sa.count.toNat →
      sa.readSlotBytes a'.data j = sa.readSlot sPost (b.dataPtr i.val) (UInt64.ofNat j) :=
    fun j hj => sa.readBytes_slot_of_mem hf hMem hj
  refine ⟨a', hC, hO, hS, hE, hHdr, hSlots, ?_⟩
  apply List.ext_getElem
  · simp [slotListBytes_length, slotList, arraySnapshot_length]
  · intro j hj1 hj2
    have hj : j < sa.count.toNat := by simpa [slotListBytes_length] using hj1
    rw [sa.slotListBytes_getElem _ hj, hSlots j hj]
    change sa.readSlot sPost (b.dataPtr i.val) (UInt64.ofNat j) =
      (arraySnapshot sPost (sa.arrBase (b.dataPtr i.val)) sa.count.toNat sa.stride sa.elem.read)[j]'(by
        rw [arraySnapshot_length]; exact hj)
    rw [arraySnapshot_getElem _ _ _ _ _ hj, ← sa.slotPtr_eq_slotAddr]
    rfl

/-- Post-`commitTx` `ByteArray` readback from `AccMemUnchanged` on slot header (e.g. across CPIs). -/
theorem readBytes_commitTx_of_accUnch {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (b : TxSlotBundle c metas signers ix progId k)
    {sMid sPost : SvmState}
    {i : Fin k} (hnd : b.nonDup i = true) {oldAcct : ChainAcct}
    (hOld : c.accts (b.key i) = some oldAcct)
    (hSz : sa.totalSize.toNat ≤ oldAcct.data.size)
    (hWrt : metaIsWritable metas (b.key i) = true)
    (hLive : oldAcct.lamports ≠ 0)
    (hHdrU : AccMemUnchanged b.sPre sPost (b.slotPtr i.val) 88)
    (hDataU : AccMemUnchanged sMid sPost (b.dataPtr i.val) (UInt64.ofNat (b.acct i).data.size)) :
    ∃ a', (commitTx c metas signers sPost).accts (b.key i) = some a' ∧
      a'.owner = oldAcct.owner ∧ a'.data.size = oldAcct.data.size ∧ a'.executable = oldAcct.executable ∧
      sa.readHdrBytes a'.data = sa.readHdr sMid (b.dataPtr i.val) ∧
      (∀ j : Nat, j < sa.count.toNat →
        sa.readSlotBytes a'.data j = sa.readSlot sMid (b.dataPtr i.val) (UInt64.ofNat j)) ∧
      sa.slotListBytes a'.data = sa.slotList sMid (b.dataPtr i.val) := by
  have hI := b.slot_info hnd
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have hSv88 : SpanValid (b.slotPtr i.val) 88 := ⟨by omega, by omega⟩
  have hOwnU : ∀ x : UInt64, inSpanNat (b.slotPtr i.val + 40) 32 x → sPost.mem x = b.sPre.mem x := fun x hx => by
    have h40 : (b.slotPtr i.val + 40).toNat = (b.slotPtr i.val).toNat + 40 :=
      u64_add_toNat_noWrap (by have : (40 : UInt64).toNat = 40 := rfl; omega)
    unfold inSpanNat at hx
    exact (hHdrU x (by unfold inSpan; rw [h88]; omega)).symm
  have hLenU : ∀ x : UInt64, inSpanNat (b.slotPtr i.val + 80) 8 x → sPost.mem x = b.sPre.mem x := fun x hx => by
    have h80 : (b.slotPtr i.val + 80).toNat = (b.slotPtr i.val).toNat + 80 :=
      u64_add_toNat_noWrap (by have : (80 : UInt64).toNat = 80 := rfl; omega)
    unfold inSpanNat at hx
    exact (hHdrU x (by unfold inSpan; rw [h88]; omega)).symm
  have hOr0 : b.acct i = oldAcct := by
    unfold TxSlotBundle.acct Chain.acctOrEmpty
    rw [hOld]
  have hLamNz : sPost.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) ≠ 0 := by
    have hEq := (hHdrU.readU64 (off := ABI.accLamportsOffset) hSv88 (by decide)).symm
    change sPost.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) =
        b.sPre.readU64 (b.slotPtr i.val + ABI.accLamportsOffset) at hEq
    rw [hEq, hI.2.2.2.2.2.1]
    exact (congrArg ChainAcct.lamports hOr0) ▸ hLive
  obtain ⟨a', hC, hO, hS, hE, hB8, _, _, _, _⟩ :=
    b.commitTx_dirty_readback sPost hnd hOld hWrt hLamNz hOwnU hLenU
  have hOr : b.acct i = oldAcct := by unfold TxSlotBundle.acct Chain.acctOrEmpty; rw [hOld]
  have hSv := (b.slot_spanValid hnd).1
  rw [hOr] at hSv
  have hSzLt : oldAcct.data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 := by
    rw [← hOr]; exact b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hSData : (UInt64.ofNat (b.acct i).data.size).toNat = oldAcct.data.size := by
    rw [hOr, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hSvTot : SpanValid (b.dataPtr i.val) sa.totalSize :=
    ⟨hSv.1, by have := hSv.2; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this; omega⟩
  have hf := sa.frame_of_spanValid hSvTot
  have hMem : ∀ off : Nat, off < sa.totalSize.toNat →
      byteArrayRead a'.data off = sMid.mem (b.dataPtr i.val + UInt64.ofNat off) := fun off hoff => by
    have hPost := hB8 off (by omega)
    have hD := hDataU (b.dataPtr i.val + UInt64.ofNat off) (by
      have hTotLt : sa.totalSize.toNat < 2 ^ 64 := by rw [sa.totalSize_toNat]; exact sa.hTotNW
      have hOff : (b.dataPtr i.val + UInt64.ofNat off).toNat = (b.dataPtr i.val).toNat + off :=
        u64_add_ofNat_toNat_noWrap (by have := hSvTot.2; omega)
      unfold inSpan; rw [hOff, hSData]; exact ⟨Nat.le_add_right _ _, by omega⟩)
    exact hPost.trans hD.symm
  have hHdr : sa.readHdrBytes a'.data = sa.readHdr sMid (b.dataPtr i.val) :=
    sa.hdr.readBytes_eq hf.hdr_spanValid fun off hoff =>
      hMem off (by rw [sa.totalSize_toNat]; omega)
  have hSlots : ∀ j : Nat, j < sa.count.toNat →
      sa.readSlotBytes a'.data j = sa.readSlot sMid (b.dataPtr i.val) (UInt64.ofNat j) :=
    fun j hj => sa.readBytes_slot_of_mem hf hMem hj
  refine ⟨a', hC, hO, hS, hE, hHdr, hSlots, ?_⟩
  apply List.ext_getElem
  · simp [slotListBytes_length, slotList, arraySnapshot_length]
  · intro j hj1 hj2
    have hj : j < sa.count.toNat := by simpa [slotListBytes_length] using hj1
    rw [sa.slotListBytes_getElem _ hj, hSlots j hj]
    change sa.readSlot sMid (b.dataPtr i.val) (UInt64.ofNat j) =
      (arraySnapshot sMid (sa.arrBase (b.dataPtr i.val)) sa.count.toNat sa.stride sa.elem.read)[j]'(by
        rw [arraySnapshot_length]; exact hj)
    rw [arraySnapshot_getElem _ _ _ _ _ hj, ← sa.slotPtr_eq_slotAddr]
    rfl

end Ops

end TypedStructArray


end LeanSVM.Verify

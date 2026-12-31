import LeanSVM.Compiler.CpiContract
import LeanSVM.Compiler.CpiPriv
import LeanSVM.Verify.CpiInvokeClear
import LeanSVM.Verify.DslCallSigner
import LeanSVM.Verify.DslBoundCpiCore
import LeanSVM.Verify.Hygiene

/-!
# The signer seeds of a declared call show nothing private (`lean-svm#173`)

The seed tables lie on the stack and the seeds themselves on the stack or in the account input. So `Seen.seeds` holds
for every signer the DSL writes.
-/

set_option autoImplicit false

namespace LeanSVM.Verify.CpiSafeSeeds

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslBoundCpiExt LeanSVM.Verify.DslPdaExt
open LeanSVM.Compiler LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerStackCell LeanSVM.Verify.CpiInvokeClear
open LeanSVM.Verify.MathSpecs
open LeanSVM.Compiler.RuntimeCpiPrivacy

/-- The seeds are not private, in every memory that agrees with `m₀` from `top` up. -/
def SeedsKept (top : Ptr) (m₀ : UInt64 → UInt8) (p len : UInt64) : Prop :=
  ∀ m : UInt64 → UInt8, (∀ a : Ptr, top.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → m a = m₀ a) →
    SeedsSeen cpiPriv m p len

/-- A call without seeds. -/
theorem SeedsKept.none (top : Ptr) (m₀ : UInt64 → UInt8) (p : UInt64) : SeedsKept top m₀ p 0 :=
  fun _ _ => ⟨Nat.zero_le _, trivial⟩

/-- A caller that agrees from further down also agrees from `top`. -/
theorem SeedsKept.lower {top lower : Ptr} {m₀ m₁ : UInt64 → UInt8} {p len : UInt64} (kept : SeedsKept top m₀ p len)
    (le : lower.toNat ≤ top.toNat)
    (same : ∀ a : Ptr, top.toNat ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → m₁ a = m₀ a) : SeedsKept lower m₁ p len :=
  fun m agree => kept m fun a h h' => (agree a (Nat.le_trans le h) h').trans (same a h h')

/-- A span of the stack between the frames of calls and the cell. -/
theorem stack_span {q : Ptr} {n : Nat} (high : AllocBound.frameTop callDepthCpi ≤ q.toNat)
    (small : q.toNat + n ≤ stackCell.toNat) : SpanVis cpiPriv q n := by
  intro off h no
  have : (q + UInt64.ofNat off).toNat = q.toNat + off :=
    u64_add_ofNat_toNat_noWrap (by have := stackCell.toNat_lt; omega)
  rcases no with frames | cell
  · omega
  · have := cell.2.1
    omega

/-- A seed as the table names it: at most 32 bytes, none private. -/
def Shown (e : Ptr × UInt64) : Prop := e.2.toNat ≤ 32 ∧ SpanVis cpiPriv e.1 e.2.toNat

theorem shown_stack {q len : Ptr} (short : len.toNat ≤ 32) (high : AllocBound.frameTop callDepthCpi ≤ q.toNat)
    (small : q.toNat + len.toNat ≤ stackCell.toNat) : Shown (q, len) :=
  ⟨short, stack_span high small⟩

theorem shown_input {q len : Ptr} (short : len.toNat ≤ 32) (low : ACC_MEM_LO.toNat ≤ q.toNat)
    (fits : q.toNat + len.toNat ≤ 2 ^ 64) : Shown (q, len) :=
  ⟨short, input_span cpiPriv_below_acc low fits⟩

private theorem word_congr {m n : UInt64 → UInt8} {top : Nat}
    (same : ∀ a : Ptr, top ≤ a.toNat → a.toNat < ACC_MEM_LO.toNat → m a = n a)
    {p : Ptr} (high : top ≤ p.toNat) (below : p.toNat + 8 ≤ stackCell.toNat) : memReadU64 m p = memReadU64 n p := by
  have cell : stackCell.toNat + 8 ≤ ACC_MEM_LO.toNat := by decide
  have small : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  apply u64ToLeBytes_injective
  rw [← memReadBytes_8_eq_u64ToLeBytes, ← memReadBytes_8_eq_u64ToLeBytes]
  refine memReadBytes_congr 8 fun i hi => ?_
  have := u64_add_ofNat_toNat_noWrap (a := p) (k := i) (by omega)
  exact same _ (by omega) (by omega)

/-- The slices of one group, read back from the table. -/
private theorem group_seen {m : UInt64 → UInt8} : ∀ (entries : List (Ptr × UInt64)) (table : Ptr),
    AllocBound.frameTop callDepthCpi ≤ table.toNat → table.toNat + 16 * entries.length ≤ stackCell.toNat →
    (∀ i (h : i < entries.length), memReadU64 m (table + UInt64.ofNat (16 * i)) = entries[i].1 ∧
      memReadU64 m (table + UInt64.ofNat (16 * i) + 8) = entries[i].2) →
    (∀ e ∈ entries, Shown e) → GroupSeen cpiPriv m table entries.length
  | [], _, _, _, _, _ => trivial
  | e :: rest, table, high, small, words, each => by
    have cell : stackCell.toNat + 32 < 2 ^ 64 := by decide
    simp only [List.length_cons] at small
    have first := words 0 (Nat.succ_pos _)
    simp only [Nat.mul_zero, List.getElem_cons_zero] at first
    rw [show table + UInt64.ofNat 0 = table from UInt64.add_zero _] at first
    have h16 : (table + 16).toNat = table.toNat + 16 := u64_add_ofNat_toNat_noWrap (k := 16) (by omega)
    have shown := each e List.mem_cons_self
    refine ⟨stack_span high (by omega), first.2 ▸ shown.1, by rw [first.1, first.2]; exact shown.2,
      group_seen rest (table + 16) (by omega) (by omega) (fun i h => ?_)
        (fun x hx => each x (List.mem_cons_of_mem _ hx))⟩
    have next := words (i + 1) (Nat.succ_lt_succ h)
    simp only [List.getElem_cons_succ] at next
    rw [show table + UInt64.ofNat (16 * (i + 1)) = table + 16 + UInt64.ofNat (16 * i) by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm, UInt64.ofNat_add, UInt64.add_assoc]
      rfl] at next
    exact next

/-- **One group of seeds**: its header at `group`, its table of slices at `table`, both on the stack. -/
theorem seedsKept_one {top group table : Ptr} {m₀ : UInt64 → UInt8} (entries : List (Ptr × UInt64))
    (floor : AllocBound.frameTop callDepthCpi ≤ top.toNat)
    (groupLo : top.toNat ≤ group.toNat) (groupHi : group.toNat + 16 ≤ stackCell.toNat)
    (tableLo : top.toNat ≤ table.toNat) (tableHi : table.toNat + 16 * entries.length ≤ stackCell.toNat)
    (few : entries.length ≤ 16)
    (header : memReadU64 m₀ group = table) (count : memReadU64 m₀ (group + 8) = UInt64.ofNat entries.length)
    (words : ∀ i (h : i < entries.length), memReadU64 m₀ (table + UInt64.ofNat (16 * i)) = entries[i].1 ∧
      memReadU64 m₀ (table + UInt64.ofNat (16 * i) + 8) = entries[i].2)
    (each : ∀ e ∈ entries, Shown e) : SeedsKept top m₀ group 1 := by
  intro m same
  have cell : stackCell.toNat + 32 < 2 ^ 64 := by decide
  have h8 : (group + 8).toNat = group.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have len : (UInt64.ofNat entries.length).toNat = entries.length := Nat.mod_eq_of_lt (by omega)
  have header' : memReadU64 m group = table := (word_congr same groupLo (by omega)).trans header
  have count' : memReadU64 m (group + 8) = UInt64.ofNat entries.length :=
    (word_congr same (by omega) (by omega)).trans count
  have table' : GroupSeen cpiPriv m table entries.length := by
    refine group_seen entries table (by omega) tableHi (fun i h => ?_) each
    have at_ : (table + UInt64.ofNat (16 * i)).toNat = table.toNat + 16 * i :=
      u64_add_ofNat_toNat_noWrap (by omega)
    have at8 : (table + UInt64.ofNat (16 * i) + 8).toNat = table.toNat + 16 * i + 8 := by
      rw [← at_]
      exact u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact ⟨(word_congr same (by omega) (by omega)).trans (words i h).1,
      (word_congr same (by omega) (by omega)).trans (words i h).2⟩
  have num : (memReadU64 m (group + 8)).toNat = entries.length := by rw [count', len]
  refine ⟨by decide, stack_span (by omega) groupHi, by omega, by rw [header', num]; exact table', trivial⟩

/-! ## The signer of a checked address -/

private theorem item_shown {ι : Type} (item : PdaSeedItem ι) (p : Query.Cursor ι) {empty slot : Ptr}
    (above : item.ptrAbove p ACC_MEM_LO)
    (emptyAt : AllocBound.frameTop callDepthCpi ≤ empty.toNat ∧ empty.toNat ≤ stackCell.toNat)
    (slotAt : AllocBound.frameTop callDepthCpi ≤ slot.toNat ∧ slot.toNat + 8 ≤ stackCell.toNat) :
    Shown (item.pair p empty slot) := by
  cases item with
  | none => exact shown_stack (by decide) emptyAt.1 (by simpa using emptyAt.2)
  | key k => exact shown_input (by decide) above.1 above.2
  | u64Ix off => exact shown_input (by decide) above.1 above.2
  | u64Field i off => exact shown_input (by decide) above.1 above.2
  | u64Const v => exact shown_stack (by decide) slotAt.1 slotAt.2

private theorem table_sp (buf : Ptr) (first second : List UInt64) (x : SvmState) (a : UInt64) (v : UInt32)
    (b : UInt64) (c : UInt8) :
    (writeU64Table buf 120 second (((writeU64Table buf 0 first x).writeU32 a v).writeU8 b c)).stackSp = x.stackSp :=
  (writeU64Table_meta buf 120 second _).1.trans (writeU64Table_meta buf 0 first x).1

/-- The state `writeTable` leaves, as consecutive words. -/
private theorem table_written {ι : Type} (seeds : PdaSeeds ι) (p : Query.Cursor ι) (bumpPtr : Ptr → Ptr)
    (bump : UInt8) (s : SvmState) (buf : Ptr) (bufEq : buf = s.stackSp - 144) :
    seeds.writeTable p bumpPtr bump s = .ok buf (writeU64Table buf 120
      [seeds.seed1.constVal, seeds.seed2.constVal, seeds.seed3.constVal]
      (((writeU64Table buf 0 [buf + 112, 4,
        (seeds.seed1.pair p (buf + 112) (buf + 120)).1, (seeds.seed1.pair p (buf + 112) (buf + 120)).2,
        (seeds.seed2.pair p (buf + 112) (buf + 128)).1, (seeds.seed2.pair p (buf + 112) (buf + 128)).2,
        (seeds.seed3.pair p (buf + 112) (buf + 136)).1, (seeds.seed3.pair p (buf + 112) (buf + 136)).2,
        bumpPtr buf, 1] { s with stackSp := buf }).writeU32 (buf + 112) seeds.tag).writeU8 (buf + 116) bump)) := by
  have alloc : stackAlloc 144 s = .ok buf { s with stackSp := buf } := by
    rw [bufEq]
    rfl
  unfold PdaSeeds.writeTable
  simp only [Bind.bind, SolanaM.bind, alloc, storeU64, storeU32, storeU8, rawStoreU64, rawStoreU32, rawStoreU8]
  rfl

theorem signer_write_kept {ι : Type} (signer : PdaSigner ι) (p : Query.Cursor ι) {s t : SvmState} {group : Ptr}
    (room : AllocBound.frameTop callDepthCpi + 160 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ stackCell.toNat)
    (above : signer.toPdaSeeds.ptrsAbove p ACC_MEM_LO) (run : signer.write p s = .ok group t) :
    SeedsKept t.stackSp t.mem group 1 := by
  have cell : stackCell.toNat + 32 < 2 ^ 64 := by decide
  have h144 : (144 : UInt64).toNat = 144 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  obtain ⟨buf, bufEq⟩ : ∃ b : UInt64, b = s.stackSp - 144 := ⟨_, rfl⟩
  have bufNat : buf.toNat = s.stackSp.toNat - 144 := by
    rw [bufEq, UInt64.toNat_sub_of_le s.stackSp 144 (UInt64.le_iff_toNat_le.mpr (by omega)), h144]
  have at_ : ∀ k : UInt64, k.toNat ≤ 144 → (buf + k).toNat = buf.toNat + k.toNat := fun k h => by
    rw [UInt64.toNat_add]
    exact Nat.mod_eq_of_lt (by omega)
  let one := signer.seed1.pair p (buf + 112) (buf + 120)
  let two := signer.seed2.pair p (buf + 112) (buf + 128)
  let three := signer.seed3.pair p (buf + 112) (buf + 136)
  let descs : List UInt64 := [buf + 112, 4, one.1, one.2, two.1, two.2, three.1, three.2, buf + 116, 1]
  let cvals : List UInt64 := [signer.seed1.constVal, signer.seed2.constVal, signer.seed3.constVal]
  obtain ⟨u, uEq⟩ : ∃ u : SvmState, u = writeU64Table buf 120 cvals (((writeU64Table buf 0 descs
      { s with stackSp := buf }).writeU32 (buf + 112) signer.tag).writeU8 (buf + 116) signer.bump) := ⟨_, rfl⟩
  have wrote : signer.toPdaSeeds.writeTable p (fun b => b + 116) signer.bump s = .ok buf u := by
    rw [uEq]
    exact table_written signer.toPdaSeeds p (fun b => b + 116) signer.bump s buf bufEq
  have uSp : u.stackSp = buf := by
    rw [uEq]
    exact table_sp buf _ _ _ _ _ _ _
  obtain ⟨g, gEq⟩ : ∃ g : UInt64, g = buf - 16 := ⟨_, rfl⟩
  have gNat : g.toNat = buf.toNat - 16 := by
    rw [gEq, UInt64.toNat_sub_of_le buf 16 (UInt64.le_iff_toNat_le.mpr (by omega)), h16]
  have written : signer.write p s = .ok g
      ((({ u with stackSp := g } : SvmState).writeU64 g buf).writeU64 (g + 8) 5) := by
    have alloc : stackAlloc 16 u = .ok g { u with stackSp := g } := by
      rw [gEq, ← uSp]
      rfl
    unfold PdaSigner.write
    simp only [Bind.bind, SolanaM.bind, wrote, alloc, storeU64, rawStoreU64]
    rw [show g + 0 = g from UInt64.add_zero _]
    rfl
  rw [written] at run
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj run
  have g8 : (g + 8).toNat = g.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  -- the words of the table, in the state after the group
  have desc : ∀ (i : Nat) (hi : i < 10), ((({ u with stackSp := g } : SvmState).writeU64 g buf).writeU64
      (g + 8) 5).readU64 (buf + UInt64.ofNat (8 * i)) = descs[i] := fun i hi => by
    have pos : (buf + UInt64.ofNat (8 * i)).toNat = buf.toNat + 8 * i := u64_add_ofNat_toNat_noWrap (by omega)
    have kept : ((({ u with stackSp := g } : SvmState).writeU64 g buf).writeU64 (g + 8) 5).readU64
        (buf + UInt64.ofNat (8 * i)) = (writeU64Table buf 0 descs { s with stackSp := buf }).readU64
        (buf + UInt64.ofNat (8 * i)) := by
      refine readU64_congr (by omega) fun a low high => ?_
      rw [writeU64_out _ (g + 8) a _ (by omega) (by omega), writeU64_out _ g a _ (by omega) (by omega)]
      change u.mem a = _
      rw [uEq, writeU64Table_out buf 120 cvals _ a (by simp only [cvals, List.length_cons, List.length_nil]; omega)
        (Or.inl (by omega))]
      have h112 := at_ 112 (by decide)
      have h116 := at_ 116 (by decide)
      have n112 : (112 : UInt64).toNat = 112 := rfl
      have n116 : (116 : UInt64).toNat = 116 := rfl
      simp only [SvmState.writeU8, beq_false_of_ne (ne_of_toNat_ne (a := a) (b := buf + 116) (by omega)),
        Bool.false_eq_true, ↓reduceIte]
      exact writeU32_out _ (buf + 112) a _ (by omega) (Or.inl (by omega))
    rw [kept]
    have got := writeU64Table_get buf 0 descs { s with stackSp := buf } i hi
      (by simp only [descs, List.length_cons, List.length_nil]; omega)
    rwa [Nat.zero_add] at got
  have header : ((({ u with stackSp := g } : SvmState).writeU64 g buf).writeU64 (g + 8) 5).readU64 g = buf := by
    rw [readU64_congr (by omega) fun a _ high => writeU64_out _ (g + 8) a _ (by omega) (Or.inl (by omega)),
      SvmState.readU64_writeU64_same]
  have entry := fun (k : UInt64) (h : k.toNat ≤ 144) => at_ k h
  have stays : ((({ u with stackSp := g } : SvmState).writeU64 g buf).writeU64 (g + 8) 5).stackSp = g := rfl
  rw [stays]
  have shownAll : ∀ e ∈ [(buf + 112, (4 : UInt64)), one, two, three, (buf + 116, 1)], Shown e := by
    have n112 : (112 : UInt64).toNat = 112 := rfl
    have n116 : (116 : UInt64).toNat = 116 := rfl
    have h112 := at_ 112 (by decide)
    have h116 := at_ 116 (by decide)
    have h120 := at_ 120 (by decide)
    have h128 := at_ 128 (by decide)
    have h136 := at_ 136 (by decide)
    have n120 : (120 : UInt64).toNat = 120 := rfl
    have n128 : (128 : UInt64).toNat = 128 := rfl
    have n136 : (136 : UInt64).toNat = 136 := rfl
    have empty : AllocBound.frameTop callDepthCpi ≤ (buf + 112).toNat ∧ (buf + 112).toNat ≤ stackCell.toNat := by
      omega
    intro e h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact shown_stack (by decide) empty.1 (by change (buf + 112).toNat + 4 ≤ _; omega)
    · exact item_shown _ p above.2.1 empty (by omega)
    · exact item_shown _ p above.2.2.1 empty (by omega)
    · exact item_shown _ p above.2.2.2 empty (by omega)
    · exact shown_stack (by decide) (by omega) (by change (buf + 116).toNat + 1 ≤ _; omega)
  refine seedsKept_one [(buf + 112, 4), one, two, three, (buf + 116, 1)] (table := buf) (by omega)
    (Nat.le_refl _) (by omega) (by omega) (by simp only [List.length_cons, List.length_nil]; omega)
    (by simp only [List.length_cons, List.length_nil]; omega)
    ((memReadU64_eq_readU64 _ _).trans header)
    ((memReadU64_eq_readU64 _ _).trans (SvmState.readU64_writeU64_same _ _ _)) (fun i hi => ?_) shownAll
  have eight : buf + UInt64.ofNat (16 * i) + 8 = buf + UInt64.ofNat (8 * (2 * i + 1)) := by
    rw [UInt64.add_assoc, show 8 * (2 * i + 1) = 16 * i + 8 by omega, UInt64.ofNat_add]
    rfl
  have even : 16 * i = 8 * (2 * i) := by omega
  rw [eight, even]
  simp only [List.length_cons, List.length_nil] at hi
  rw [memReadU64_eq_readU64, memReadU64_eq_readU64, desc (2 * i) (by omega), desc (2 * i + 1) (by omega)]
  match i, hi with
  | 0, _ => exact ⟨rfl, rfl⟩
  | 1, _ => exact ⟨rfl, rfl⟩
  | 2, _ => exact ⟨rfl, rfl⟩
  | 3, _ => exact ⟨rfl, rfl⟩
  | 4, _ => exact ⟨rfl, rfl⟩

/-! ## Seeds that the handler names -/

/-- A table and its group header written as consecutive words, from `buf + o`. -/
theorem words_kept (buf : Ptr) (o : Nat) (low : o ≤ 4096) (u : SvmState) (entries : List (Ptr × UInt64)) (descs : List UInt64) (n : Nat)
    (num : entries.length = n) (size : descs.length = 2 * n + 2) (few : n ≤ 16)
    (floor : AllocBound.frameTop callDepthCpi ≤ buf.toNat) (top : buf.toNat + o + 8 * descs.length ≤ stackCell.toNat)
    (pairs : ∀ i (h : i < n), descs[2 * i]'(by omega) = (entries[i]'(by omega)).1 ∧
      descs[2 * i + 1]'(by omega) = (entries[i]'(by omega)).2)
    (header : descs[2 * n]'(by omega) = buf + UInt64.ofNat o) (count : descs[2 * n + 1]'(by omega) = UInt64.ofNat n)
    (each : ∀ e ∈ entries, Shown e) :
    SeedsKept buf (writeU64Table buf o descs u).mem (buf + UInt64.ofNat (o + 16 * n)) 1 := by
  have cell : stackCell.toNat + 32 < 2 ^ 64 := by decide
  have word : ∀ (i : Nat) (h : i < descs.length),
      memReadU64 (writeU64Table buf o descs u).mem (buf + UInt64.ofNat (o + 8 * i)) = descs[i] := fun i h => by
    rw [memReadU64_eq_readU64]
    exact writeU64Table_get buf o descs u i h (by omega)
  have table : (buf + UInt64.ofNat o).toNat = buf.toNat + o := u64_add_ofNat_toNat_noWrap (by omega)
  have group : (buf + UInt64.ofNat (o + 16 * n)).toNat = buf.toNat + (o + 16 * n) :=
    u64_add_ofNat_toNat_noWrap (by omega)
  subst num
  refine seedsKept_one entries (table := buf + UInt64.ofNat o) floor (by omega) (by omega) (by omega) (by omega) few
    ?_ ?_ (fun i h => ?_) each
  · rw [show o + 16 * entries.length = o + 8 * (2 * entries.length) by omega, word _ (by omega), header]
  · rw [show buf + UInt64.ofNat (o + 16 * entries.length) + 8 =
        buf + UInt64.ofNat (o + 8 * (2 * entries.length + 1)) by
      rw [show o + 8 * (2 * entries.length + 1) = o + 16 * entries.length + 8 by omega,
        UInt64.ofNat_add (o + 16 * entries.length) 8, ← UInt64.add_assoc]
      rfl, word _ (by omega), count]
  · have first : buf + UInt64.ofNat o + UInt64.ofNat (16 * i) = buf + UInt64.ofNat (o + 8 * (2 * i)) := by
      rw [show o + 8 * (2 * i) = o + 16 * i by omega, UInt64.ofNat_add, ← UInt64.add_assoc]
    have second : buf + UInt64.ofNat o + UInt64.ofNat (16 * i) + 8 = buf + UInt64.ofNat (o + 8 * (2 * i + 1)) := by
      rw [first, show o + 8 * (2 * i + 1) = o + 8 * (2 * i) + 8 by omega, UInt64.ofNat_add (o + 8 * (2 * i)) 8,
        ← UInt64.add_assoc]
      rfl
    rw [second, first, word _ (by omega), word _ (by omega)]
    exact pairs i h

/-- The keys that seeds name lie in the account input. -/
def KeyShown (p : Ptr) : Prop := ACC_MEM_LO.toNat ≤ p.toNat ∧ p.toNat + 32 ≤ 2 ^ 64

/-- What a signer needs of where its seeds lie. -/
def SignerShown {ι : Type} (p : Query.Cursor ι) : Option (CallSigner ι) → Prop
  | none => True
  | some (.checked signer) => signer.toPdaSeeds.ptrsAbove p ACC_MEM_LO
  | some (.seeds pda) => (∀ k ∈ pda.seed1, KeyShown (keyPtrExt p k)) ∧ ∀ k ∈ pda.seed2, KeyShown (keyPtrExt p k)

private theorem pda_write_kept {ι : Type} (spec : PdaSpecN ι) (p : Query.Cursor ι) {s t : SvmState} {group : Ptr}
    (room : AllocBound.frameTop callDepthCpi + 160 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ stackCell.toNat)
    (one : ∀ k ∈ spec.seed1, KeyShown (keyPtrExt p k)) (two : ∀ k ∈ spec.seed2, KeyShown (keyPtrExt p k))
    (run : spec.write p s = .ok group t) : SeedsKept t.stackSp t.mem group 1 := by
  have cell : stackCell.toNat + 32 < 2 ^ 64 := by decide
  -- one shape per number of keys
  have finish : ∀ (size : UInt64) (entries : List (Ptr × UInt64)) (descs : List UInt64) (n : Nat) (buf : Ptr)
      (u : SvmState), buf.toNat = s.stackSp.toNat - size.toNat → size.toNat ≤ 160 →
      8 + 8 * descs.length ≤ size.toNat → entries.length = n → descs.length = 2 * n + 2 → n ≤ 16 →
      u.stackSp = buf → group = buf + UInt64.ofNat (8 + 16 * n) → t = writeU64Table buf 8 descs u →
      (∀ h : descs.length = 2 * n + 2, ∀ i (h' : i < n), ∀ h'' : i < entries.length,
        descs[2 * i]'(by omega) = entries[i].1 ∧ descs[2 * i + 1]'(by omega) = entries[i].2) →
      (∀ h : descs.length = 2 * n + 2, descs[2 * n]'(by omega) = buf + 8 ∧
        descs[2 * n + 1]'(by omega) = UInt64.ofNat n) →
      (∀ e ∈ entries, Shown e) → SeedsKept t.stackSp t.mem group 1 := by
    intro size entries descs n buf u bufNat small fits num len few usp groupEq tEq pairs tail each
    have sp : t.stackSp = buf := by rw [tEq]; exact (writeU64Table_meta buf 8 descs u).1.trans usp
    rw [sp, groupEq, tEq]
    exact words_kept buf 8 (by decide) u entries descs n num len few (by omega) (by omega)
      (fun i h => pairs len i h (by omega)) (tail len).1 (tail len).2 each
  have alloc : ∀ size : UInt64, ((size + 7) &&& 0xfffffffffffffff8) = size → size.toNat ≤ 160 →
      stackAlloc size s = .ok (s.stackSp - size) { s with stackSp := s.stackSp - size } ∧
        (s.stackSp - size).toNat = s.stackSp.toNat - size.toNat := fun size aligned small =>
    ⟨stackAlloc_ok_ext s size aligned,
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))⟩
  have own : ∀ (buf : Ptr) (k size : UInt64), buf.toNat = s.stackSp.toNat - size.toNat → size.toNat ≤ 160 →
      k.toNat + 1 ≤ size.toNat → AllocBound.frameTop callDepthCpi ≤ (buf + k).toNat ∧
        (buf + k).toNat = buf.toNat + k.toNat ∧ (buf + k).toNat < stackCell.toNat := by
    intro buf k size h small le
    have : (buf + k).toNat = buf.toNat + k.toNat := by
      rw [UInt64.toNat_add]
      exact Nat.mod_eq_of_lt (by omega)
    omega
  unfold PdaSpecN.write at run
  cases h1 : spec.seed1 <;> cases h2 : spec.seed2 <;> simp only [h1, h2] at run
  case none.none =>
    obtain ⟨al, nat⟩ := alloc 56 (by decide) (by decide)
    obtain ⟨buf, bufEq⟩ : ∃ b : UInt64, b = s.stackSp - 56 := ⟨_, rfl⟩
    rw [← bufEq] at al nat
    have n56 : (56 : UInt64).toNat = 56 := rfl
    have written : (stackAlloc 56 >>= fun sbuf => CPI.writePdaSigner2 sbuf spec.tag spec.bump) s =
        .ok (buf + UInt64.ofNat (8 + 16 * 2)) (writeU64Table buf 8 [buf, 4, buf + 4, 1, buf + 8, 2]
          (({ s with stackSp := buf }.writeU32 buf spec.tag).writeU8 (buf + 4) spec.bump)) := by
      change SolanaM.bind _ _ s = _
      unfold SolanaM.bind
      rw [al]
      simp only [CPI.writePdaSigner2, Bind.bind, SolanaM.bind, storeU64, storeU32, storeU8, rawStoreU64, rawStoreU32,
        rawStoreU8, UInt64.add_zero, UInt64.add_assoc]
      rfl
    rw [written] at run
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj run
    have b4 := own buf 4 56 nat (by decide) (by decide)
    have n4 : (4 : UInt64).toNat = 4 := rfl
    have n1 : (1 : UInt64).toNat = 1 := rfl
    refine finish 56 [(buf, 4), (buf + 4, 1)] _ 2 buf _ nat (by decide) (by simp [n56]) rfl rfl (by decide) rfl rfl
      rfl (fun _ i h _ => ?_) (fun _ => ⟨rfl, rfl⟩) (fun e h => ?_)
    · match i, h with
      | 0, _ => exact ⟨rfl, rfl⟩
      | 1, _ => exact ⟨rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact shown_stack (by decide) (by omega) (by change buf.toNat + 4 ≤ _; omega)
      · exact shown_stack (by decide) b4.1 (by change (buf + 4).toNat + 1 ≤ _; omega)
  case some.none first =>
    obtain ⟨al, nat⟩ := alloc 72 (by decide) (by decide)
    obtain ⟨buf, bufEq⟩ : ∃ b : UInt64, b = s.stackSp - 72 := ⟨_, rfl⟩
    rw [← bufEq] at al nat
    have n72 : (72 : UInt64).toNat = 72 := rfl
    have key := one first h1
    have written : (stackAlloc 72 >>= fun sbuf => CPI.writePdaSigner3 sbuf spec.tag (keyPtrExt p first) spec.bump) s =
        .ok (buf + UInt64.ofNat (8 + 16 * 3)) (writeU64Table buf 8 [buf, 4, keyPtrExt p first, 32, buf + 4, 1, buf + 8, 3]
          (({ s with stackSp := buf }.writeU32 buf spec.tag).writeU8 (buf + 4) spec.bump)) := by
      change SolanaM.bind _ _ s = _
      unfold SolanaM.bind
      rw [al]
      simp only [CPI.writePdaSigner3, Bind.bind, SolanaM.bind, storeU64, storeU32, storeU8, rawStoreU64, rawStoreU32,
        rawStoreU8, UInt64.add_zero, UInt64.add_assoc]
      rfl
    rw [written] at run
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj run
    have b4 := own buf 4 72 nat (by decide) (by decide)
    have n4 : (4 : UInt64).toNat = 4 := rfl
    refine finish 72 [(buf, 4), (keyPtrExt p first, 32), (buf + 4, 1)] _ 3 buf _ nat (by decide) (by simp [n72]) rfl rfl
      (by omega) rfl rfl rfl (fun _ i h _ => ?_) (fun _ => ⟨rfl, rfl⟩) (fun e h => ?_)
    · match i, h with
      | 0, _ => exact ⟨rfl, rfl⟩
      | 1, _ => exact ⟨rfl, rfl⟩
      | 2, _ => exact ⟨rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact shown_stack (by decide) (by omega) (by change buf.toNat + 4 ≤ _; omega)
      · exact shown_input (by decide) key.1 key.2
      · exact shown_stack (by decide) b4.1 (by change (buf + 4).toNat + 1 ≤ _; omega)
  case none.some second =>
    obtain ⟨al, nat⟩ := alloc 72 (by decide) (by decide)
    obtain ⟨buf, bufEq⟩ : ∃ b : UInt64, b = s.stackSp - 72 := ⟨_, rfl⟩
    rw [← bufEq] at al nat
    have n72 : (72 : UInt64).toNat = 72 := rfl
    have key := two second h2
    have written : (stackAlloc 72 >>= fun sbuf => CPI.writePdaSigner3 sbuf spec.tag (keyPtrExt p second) spec.bump) s =
        .ok (buf + UInt64.ofNat (8 + 16 * 3)) (writeU64Table buf 8 [buf, 4, keyPtrExt p second, 32, buf + 4, 1, buf + 8, 3]
          (({ s with stackSp := buf }.writeU32 buf spec.tag).writeU8 (buf + 4) spec.bump)) := by
      change SolanaM.bind _ _ s = _
      unfold SolanaM.bind
      rw [al]
      simp only [CPI.writePdaSigner3, Bind.bind, SolanaM.bind, storeU64, storeU32, storeU8, rawStoreU64, rawStoreU32,
        rawStoreU8, UInt64.add_zero, UInt64.add_assoc]
      rfl
    rw [written] at run
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj run
    have b4 := own buf 4 72 nat (by decide) (by decide)
    have n4 : (4 : UInt64).toNat = 4 := rfl
    refine finish 72 [(buf, 4), (keyPtrExt p second, 32), (buf + 4, 1)] _ 3 buf _ nat (by decide) (by simp [n72]) rfl rfl
      (by omega) rfl rfl rfl (fun _ i h _ => ?_) (fun _ => ⟨rfl, rfl⟩) (fun e h => ?_)
    · match i, h with
      | 0, _ => exact ⟨rfl, rfl⟩
      | 1, _ => exact ⟨rfl, rfl⟩
      | 2, _ => exact ⟨rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact shown_stack (by decide) (by omega) (by change buf.toNat + 4 ≤ _; omega)
      · exact shown_input (by decide) key.1 key.2
      · exact shown_stack (by decide) b4.1 (by change (buf + 4).toNat + 1 ≤ _; omega)
  case some.some first second =>
    obtain ⟨al, nat⟩ := alloc 88 (by decide) (by decide)
    obtain ⟨buf, bufEq⟩ : ∃ b : UInt64, b = s.stackSp - 88 := ⟨_, rfl⟩
    rw [← bufEq] at al nat
    have n88 : (88 : UInt64).toNat = 88 := rfl
    have key1 := one first h1
    have key2 := two second h2
    have written : (stackAlloc 88 >>= fun sbuf => CPI.writePdaSigner4 sbuf spec.tag (keyPtrExt p first)
        (keyPtrExt p second) spec.bump) s = .ok (buf + UInt64.ofNat (8 + 16 * 4)) (writeU64Table buf 8
          [buf, 4, keyPtrExt p first, 32, keyPtrExt p second, 32, buf + 4, 1, buf + 8, 4]
          (({ s with stackSp := buf }.writeU32 buf spec.tag).writeU8 (buf + 4) spec.bump)) := by
      change SolanaM.bind _ _ s = _
      unfold SolanaM.bind
      rw [al]
      simp only [CPI.writePdaSigner4, Bind.bind, SolanaM.bind, storeU64, storeU32, storeU8, rawStoreU64, rawStoreU32,
        rawStoreU8, UInt64.add_zero, UInt64.add_assoc]
      rfl
    rw [written] at run
    obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj run
    have b4 := own buf 4 88 nat (by decide) (by decide)
    have n4 : (4 : UInt64).toNat = 4 := rfl
    refine finish 88 [(buf, 4), (keyPtrExt p first, 32), (keyPtrExt p second, 32), (buf + 4, 1)] _ 4 buf _ nat
      (by decide) (by simp [n88]) rfl rfl (by omega) rfl rfl rfl (fun _ i h _ => ?_) (fun _ => ⟨rfl, rfl⟩)
      (fun e h => ?_)
    · match i, h with
      | 0, _ => exact ⟨rfl, rfl⟩
      | 1, _ => exact ⟨rfl, rfl⟩
      | 2, _ => exact ⟨rfl, rfl⟩
      | 3, _ => exact ⟨rfl, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact shown_stack (by decide) (by omega) (by change buf.toNat + 4 ≤ _; omega)
      · exact shown_input (by decide) key1.1 key1.2
      · exact shown_input (by decide) key2.1 key2.2
      · exact shown_stack (by decide) b4.1 (by change (buf + 4).toNat + 1 ≤ _; omega)

theorem signer_kept {ι : Type} (signer : CallSigner ι) (p : Query.Cursor ι) {s t : SvmState} {group : Ptr}
    (room : AllocBound.frameTop callDepthCpi + 160 ≤ s.stackSp.toNat) (top : s.stackSp.toNat ≤ stackCell.toNat)
    (shown : SignerShown p (some signer)) (run : signer.write p s = .ok group t) :
    SeedsKept t.stackSp t.mem group 1 := by
  cases signer with
  | seeds pda => exact pda_write_kept pda p room top shown.1 shown.2 run
  | checked signer => exact signer_write_kept signer p room top shown run

end LeanSVM.Verify.CpiSafeSeeds

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiSafeSeeds."

import LeanSVM.Verify.PassedWalkModel
import LeanSVM.Verify.PassedWalkRun
import LeanSVM.Verify.CommitLift

/-! What the four table loops of `PassedWalkRun` do on a table held in memory. -/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.HandlerContract

/-- The memory at `p` holds the bytes of `T`. -/
structure Window (s : SvmState) (p : Ptr) (T : ByteArray) : Prop where
  fit : p.toNat + T.size < 2 ^ 64
  held : readByteArray s p T.size = T

namespace Window
variable {s : SvmState} {p : Ptr} {T : ByteArray}

theorem byte (h : Window s p T) (off : Nat) (lt : off < T.size)
    : s.mem (p + UInt64.ofNat off) = byteArrayRead T off := by
  conv => rhs; rw [← h.held]
  rw [byteArrayRead_readByteArray _ _ _ _ lt]

theorem word (h : Window s p T) (off : Nat) (le : off + 8 ≤ T.size) :
    s.readU64 (p + UInt64.ofNat off) = byteArrayReadU64 T off := by
  conv => rhs; rw [← h.held]
  rw [byteArrayReadU64_readByteArray _ _ _ _ le (by have := h.fit; omega)]

theorem pubkey (h : Window s p T) (off : Nat) (le : off + 32 ≤ T.size) :
    readPubkey s (p + UInt64.ofNat off) = byteArrayReadPubkey T off := by
  conv => rhs; rw [← h.held]
  rw [byteArrayReadPubkey_readByteArray _ _ _ _ le h.fit]

theorem toNat_at (h : Window s p T) (off : Nat) (le : off ≤ T.size) :
    (p + UInt64.ofNat off).toNat = p.toNat + off := by
  have := h.fit
  exact u64_add_ofNat_toNat_noWrap (by omega)

theorem sub (h : Window s p T) (at_ n : Nat) (le : at_ + n ≤ T.size) :
    Window s (p + UInt64.ofNat at_) (T.extract at_ (at_ + n)) := by
  have size : (T.extract at_ (at_ + n)).size = n := by
    rw [ByteArray.size_extract]
    omega
  have start := h.toNat_at at_ (by omega)
  have := h.fit
  refine ⟨by rw [size, start]; omega, ?_⟩
  rw [size]
  refine byteArray_ext_of_read_eq (by rw [readByteArray_size, size]) fun i lt => ?_
  rw [readByteArray_size] at lt
  rw [byteArrayRead_readByteArray _ _ _ _ lt]
  have read : byteArrayRead (T.extract at_ (at_ + n)) i = byteArrayRead T (at_ + i) := by
    have a : i < (T.extract at_ (at_ + n)).size := by omega
    have b : at_ + i < T.size := by omega
    simp only [byteArrayRead, a, b, dite_true, ByteArray.getElem_extract]
  rw [read, ← h.byte (at_ + i) (by omega), UInt64.ofNat_add, UInt64.add_assoc]

end Window

/-! The loops count down, so after `i` records the pointer is at record `i` and `count - i` are left. -/

private theorem turn {i left count : UInt64} (sum : i.toNat + left.toNat = count.toNat) (more : ¬ 0 ≥ left) :
    i.toNat < count.toNat ∧ (i + 1).toNat = i.toNat + 1 ∧ (i + 1).toNat + (left - 1).toNat = count.toNat := by
  have pos : 0 < left.toNat := Nat.lt_of_not_ge fun le => more (UInt64.le_iff_toNat_le.mpr le)
  have := count.toNat_lt
  have one : (1 : UInt64).toNat = 1 := rfl
  have step : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, one, Nat.mod_eq_of_lt (by omega)]
  have le : (1 : UInt64) ≤ left := UInt64.le_iff_toNat_le.mpr pos
  refine ⟨by omega, step, ?_⟩
  rw [step, UInt64.toNat_sub_of_le _ _ le, one]
  omega

private theorem move (p i size : UInt64) : p + i * size + size = p + (i + 1) * size := by
  rw [UInt64.add_mul, UInt64.one_mul, UInt64.add_assoc]

private theorem next (i count : UInt64) (lt : ¬ i ≥ count) : (i + 1).toNat = i.toNat + 1 := by
  have : i.toNat < count.toNat := Nat.lt_of_not_ge fun h => lt (UInt64.le_iff_toNat_le.mpr h)
  have := count.toNat_lt
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]

private theorem drop_range {i count : Nat} (lt : i < count) :
    (List.range count).drop i = i :: (List.range count).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using lt), List.getElem_range]

private theorem drop_all {i left count : UInt64} (sum : i.toNat + left.toNat = count.toNat) (done : 0 ≥ left) :
    (List.range count.toNat).drop i.toNat = [] :=
  List.drop_eq_nil_of_le (by
    have : left.toNat ≤ 0 := UInt64.le_iff_toNat_le.mp done
    rw [List.length_range]
    omega)

/-- `countUsed` when `used i` is the used byte of record `i`. -/
theorem countUsed_eq {s : SvmState} {p size count : UInt64} (used : Nat → UInt8)
    (load : ∀ i : UInt64, i.toNat < count.toNat → loadU8 (p + i * size) 0 s = .ok (used i.toNat) s) :
    countUsed p size count 0 s =
      .ok (UInt64.ofNat ((List.range count.toNat).countP fun i => used i != 0)) s := by
  have all : ∀ (k : Nat) (i left acc : UInt64), left.toNat = k → i.toNat + left.toNat = count.toNat →
      countUsed (p + i * size) size left acc s =
        .ok (acc + UInt64.ofNat (((List.range count.toNat).drop i.toNat).countP fun i => used i != 0)) s := by
    intro k
    induction k with
    | zero =>
      intro i left acc hk sum
      have done : 0 ≥ left := UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq hk)
      rw [countUsed, dite_eq_left done, drop_all sum done]
      change SvmStep.ok acc s = _
      simp
    | succ k ih =>
      intro i left acc hk sum
      have more : ¬ 0 ≥ left := fun h => by
        have : left.toNat ≤ 0 := UInt64.le_iff_toNat_le.mp h
        omega
      obtain ⟨lt, step, sum'⟩ := turn sum more
      rw [countUsed, dite_eq_right more, CheckedDispatch.bind_ok (load i lt), move, ih _ _ _ (by omega) sum', step,
        drop_range lt, List.countP_cons]
      congr 1
      split
      · rw [UInt64.ofNat_add, show UInt64.ofNat 1 = 1 from rfl, UInt64.add_assoc, UInt64.add_comm 1]
      · simp
  simpa using all _ 0 count 0 rfl (by simp)

/-- `findFrom` when `used i` and `word i` are the used byte and the id word of record `i`. -/
theorem findFrom_eq {s : SvmState} {p size count gap id : UInt64} (used : Nat → UInt8) (word : Nat → UInt64)
    (load : ∀ i : UInt64, i.toNat < count.toNat → loadU8 (p + i * size) 0 s = .ok (used i.toNat) s ∧
      loadU64 (p + i * size) gap s = .ok (word i.toNat) s) :
    ∃ left, findFrom p size count gap id s = .ok left s ∧
      count - left = match (List.range count.toNat).find? fun i => used i != 0 && word i == id with
        | some i => UInt64.ofNat i
        | none => count := by
  have all : ∀ (k : Nat) (i left : UInt64), left.toNat = k → i.toNat + left.toNat = count.toNat →
      ∃ rest, findFrom (p + i * size) size left gap id s = .ok rest s ∧
        count - rest = match ((List.range count.toNat).drop i.toNat).find? fun i => used i != 0 && word i == id with
          | some i => UInt64.ofNat i
          | none => count := by
    intro k
    induction k with
    | zero =>
      intro i left hk sum
      have done : 0 ≥ left := UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq hk)
      refine ⟨0, by rw [findFrom, dite_eq_left done]; rfl, ?_⟩
      rw [drop_all sum done]
      simp
    | succ k ih =>
      intro i left hk sum
      have more : ¬ 0 ≥ left := fun h => by
        have : left.toNat ≤ 0 := UInt64.le_iff_toNat_le.mp h
        omega
      obtain ⟨lt, step, sum'⟩ := turn sum more
      obtain ⟨rest, run, is⟩ := ih (i + 1) (left - 1) (by omega) sum'
      rw [step] at is
      rw [findFrom, dite_eq_right more, CheckedDispatch.bind_ok (load i lt).1, drop_range lt, List.find?_cons, move]
      cases free : used i.toNat == 0
      · have inUse : (used i.toNat != 0) = true := by rw [bne, free]; rfl
        simp only [inUse, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        rw [CheckedDispatch.bind_ok (load i lt).2]
        cases same : word i.toNat == id
        · have other : (word i.toNat != id) = true := by rw [bne, same]; rfl
          simp only [other, ↓reduceIte]
          exact ⟨rest, run, is⟩
        · have found : (word i.toNat != id) = false := by rw [bne, same]; rfl
          refine ⟨left, by simp only [found, Bool.false_eq_true, ↓reduceIte]; rfl, ?_⟩
          simp only [UInt64.ofNat_toNat]
          have : count = i + left := UInt64.toNat_inj.mp (by
            have := count.toNat_lt
            rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), sum])
          rw [this, UInt64.add_sub_cancel]
      · have unused : (used i.toNat != 0) = false := by rw [bne, free]; rfl
        simp only [unused, Bool.false_and, ↓reduceIte]
        exact ⟨rest, run, is⟩
  simpa using all _ 0 count rfl (by simp)

/-- One byte or word of record `i`. -/
private theorem table_field {n : Nat} {t : Table n} {head : Ptr} {T : ByteArray}
    (inside : t.first.toNat + t.count.toNat * t.size.toNat ≤ T.size) (i off : UInt64) (width : Nat)
    (lt : i.toNat < t.count.toNat) (le : off.toNat + width ≤ t.size.toNat) :
    t.first.toNat + i.toNat * t.size.toNat + off.toNat + width ≤ T.size ∧
      head + t.first + i * t.size + off = head + UInt64.ofNat (t.first.toNat + i.toNat * t.size.toNat + off.toNat) := by
  have := Nat.mul_le_mul_right t.size.toNat (show i.toNat + 1 ≤ t.count.toNat by omega)
  rw [Nat.add_one_mul] at this
  refine ⟨by omega, ?_⟩
  simp only [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.add_assoc]

theorem Window.used {n : Nat} {t : Table n} {s : SvmState} {head : Ptr} {T : ByteArray} (window : Window s head T)
    (inside : t.first.toNat + t.count.toNat * t.size.toNat ≤ T.size) (used : t.used.toNat + 1 ≤ t.size.toNat)
    (i : UInt64) (lt : i.toNat < t.count.toNat) :
    loadU8 (head + t.first + t.used + i * t.size) 0 s =
      .ok (byteArrayRead T (t.first.toNat + i.toNat * t.size.toNat + t.used.toNat)) s := by
  obtain ⟨fit, at_⟩ := table_field (head := head) inside i t.used 1 lt used
  rw [(TxForward.fwd_loadU8 _ _ s).run, UInt64.add_zero, UInt64.add_assoc _ t.used, UInt64.add_comm t.used,
    ← UInt64.add_assoc]
  simp only [SvmState.readU8, at_, window.byte _
    (show t.first.toNat + i.toNat * t.size.toNat + t.used.toNat < T.size by omega)]

/-- `countUsed` on a table held in memory. -/
theorem countUsed_table {n : Nat} (t : Table n) {s : SvmState} {head : Ptr} {T : ByteArray} (window : Window s head T)
    (inside : t.first.toNat + t.count.toNat * t.size.toNat ≤ T.size) (used : t.used.toNat + 1 ≤ t.size.toNat) :
    countUsed (head + t.first + t.used) t.size t.count 0 s =
      .ok (UInt64.ofNat ((List.range t.count.toNat).countP fun j =>
        byteArrayRead T (t.first.toNat + j * t.size.toNat + t.used.toNat) != 0)) s :=
  countUsed_eq _ (window.used inside used)

/-- `findId` on a table held in memory: the first used record with this id, or `count`. -/
theorem findId_table {n : Nat} (t : Table n) {s : SvmState} {head : Ptr} {T : ByteArray} (window : Window s head T)
    (inside : t.first.toNat + t.count.toNat * t.size.toNat ≤ T.size)
    (used : t.used.toNat + 1 ≤ t.size.toNat) (idIn : t.id.toNat + 8 ≤ t.size.toNat) (id : UInt64) :
    findId t (head + t.first) id s =
      .ok (match (List.range t.count.toNat).find? (fun j =>
          byteArrayRead T (t.first.toNat + j * t.size.toNat + t.used.toNat) != 0 &&
            byteArrayReadU64 T (t.first.toNat + j * t.size.toNat + t.id.toNat) == id) with
        | some j => UInt64.ofNat j
        | none => t.count) s := by
  obtain ⟨left, run, is⟩ := findFrom_eq (s := s) (p := head + t.first + t.used) (size := t.size) (count := t.count)
    (gap := t.id - t.used) (id := id)
    (fun j => byteArrayRead T (t.first.toNat + j * t.size.toNat + t.used.toNat))
    (fun j => byteArrayReadU64 T (t.first.toNat + j * t.size.toNat + t.id.toNat)) fun i lt => by
      refine ⟨window.used inside used i lt, ?_⟩
      obtain ⟨fit, at_⟩ := table_field (head := head) inside i t.id 8 lt idIn
      rw [(TxForward.fwd_loadU64 _ _ s).run,
        show head + t.first + t.used + i * t.size + (t.id - t.used) = head + t.first + i * t.size + t.id by
          rw [UInt64.add_assoc _ t.used, UInt64.add_comm t.used, ← UInt64.add_assoc, UInt64.add_assoc _ t.used,
            UInt64.add_comm t.used, UInt64.sub_add_cancel]]
      simp only [at_, window.word _ fit]
  unfold findId
  rw [CheckedDispatch.bind_ok run, ← is]
  rfl

section Table
variable {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type} {w : Walk n len la lr α γ δ ρ}

/-- What the table loops need: the table account's data `T` at `head`, with every record inside it. -/
structure Records (w : Walk n len la lr α γ δ ρ) (s : SvmState) (head : Ptr) (T : ByteArray) : Prop where
  window : Window s head T
  inside : w.table.first.toNat + w.table.count.toNat * w.table.size.toNat ≤ T.size

namespace Records
variable {s : SvmState} {head : Ptr} {T : ByteArray}

theorem rec_le (h : Records w s head T) {j : Nat} (lt : j < w.table.count.toNat) :
    w.recAt j + w.table.size.toNat ≤ T.size := by
  have := Nat.mul_le_mul_right w.table.size.toNat (show j + 1 ≤ w.table.count.toNat by omega)
  have inside := h.inside
  rw [Nat.add_one_mul] at this
  unfold Walk.recAt
  omega

theorem ptr (w : Walk n len la lr α γ δ ρ) (head : Ptr) (i : UInt64) :
    head + w.table.first + i * w.table.size = head + UInt64.ofNat (w.recAt i.toNat) := by
  unfold Walk.recAt
  rw [UInt64.ofNat_add, UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.ofNat_toNat, UInt64.ofNat_toNat,
    UInt64.add_assoc]

/-- One byte or word of record `i`. -/
theorem field (h : Records w s head T) (i off : UInt64) (lt : i.toNat < w.table.count.toNat)
    (width : Nat) (le : off.toNat + width ≤ w.table.size.toNat) :
    w.recAt i.toNat + off.toNat + width ≤ T.size ∧
      head + w.table.first + i * w.table.size + off = head + UInt64.ofNat (w.recAt i.toNat + off.toNat) := by
  have := h.rec_le lt
  refine ⟨by omega, ?_⟩
  rw [ptr, UInt64.ofNat_add (w.recAt i.toNat), UInt64.ofNat_toNat, UInt64.add_assoc]

end Records

/-- The static sizes the loops over the table use. -/
structure Sizes (w : Walk n len la lr α γ δ ρ) : Prop where
  size : w.table.size.toNat < 65536
  used : w.table.used.toNat + 1 ≤ w.table.size.toNat
  id : w.table.id.toNat + 8 ≤ w.table.size.toNat

theorem countUsed_run (z : Sizes w) {s : SvmState} {head : Ptr} {T : ByteArray} (h : Records w s head T) :
    countUsed (head + w.table.first + w.table.used) w.table.size w.table.count 0 s =
      .ok (UInt64.ofNat ((List.range w.table.count.toNat).countP (w.inUse T))) s :=
  countUsed_table w.table h.window h.inside z.used

theorem findId_run (z : Sizes w) {s : SvmState} {head : Ptr} {T : ByteArray} (h : Records w s head T)
    (id : UInt64) :
    findId w.table (head + w.table.first) id s =
      .ok (match (List.range w.table.count.toNat).find? (fun j =>
          w.inUse T j && byteArrayReadU64 T (w.recAt j + w.table.id.toNat) == id) with
        | some j => UInt64.ofNat j
        | none => w.table.count) s :=
  findId_table w.table h.window h.inside z.used z.id id

end Table

/-- `sumWords` when `value i` is the word of record `i`: the sum, if it is a word, and else a failure. -/
theorem sumWords_eq {s : SvmState} {word size count : UInt64} (value : Nat → Nat)
    (read : ∀ i : UInt64, i.toNat < count.toNat → loadU64 (word + i * size) 0 s =
      .ok (UInt64.ofNat (value i.toNat)) s ∧ value i.toNat < 2 ^ 64) :
    sumWords word size count 0 s =
      if ((List.range count.toNat).map value).sum < 2 ^ 64 then
        .ok (UInt64.ofNat ((List.range count.toNat).map value).sum) s
      else .err Err.arithmeticOverflow s := by
  have all : ∀ (k : Nat) (i left acc : UInt64), left.toNat = k → i.toNat + left.toNat = count.toNat →
      sumWords (word + i * size) size left acc s =
        if acc.toNat + (((List.range count.toNat).drop i.toNat).map value).sum < 2 ^ 64 then
          .ok (UInt64.ofNat (acc.toNat + (((List.range count.toNat).drop i.toNat).map value).sum)) s
        else .err Err.arithmeticOverflow s := by
    intro k
    induction k with
    | zero =>
      intro i left acc hk sum
      have done : 0 ≥ left := UInt64.le_iff_toNat_le.mpr (Nat.le_of_eq hk)
      rw [sumWords, dite_eq_left done, drop_all sum done]
      simp only [List.map_nil, List.sum_nil, Nat.add_zero, acc.toNat_lt, ↓reduceIte, UInt64.ofNat_toNat]
      rfl
    | succ k ih =>
      intro i left acc hk sum
      have more : ¬ 0 ≥ left := fun h => by
        have : left.toNat ≤ 0 := UInt64.le_iff_toNat_le.mp h
        omega
      obtain ⟨lt, step, sum'⟩ := turn sum more
      obtain ⟨load, small⟩ := read i lt
      have val : (UInt64.ofNat (value i.toNat)).toNat = value i.toNat := UInt64.toNat_ofNat_of_lt' small
      rw [sumWords, dite_eq_right more, CheckedDispatch.bind_ok load, drop_range lt, List.map_cons, List.sum_cons]
      unfold checkedAdd64
      by_cases fits : acc.toNat + value i.toNat < 2 ^ 64
      · have added : (acc + UInt64.ofNat (value i.toNat)).toNat = acc.toNat + value i.toNat := by
          rw [UInt64.toNat_add, val, Nat.mod_eq_of_lt fits]
        have enough : acc + UInt64.ofNat (value i.toNat) ≥ acc := UInt64.le_iff_toNat_le.mpr (by omega)
        have rest := ih (i + 1) (left - 1) (acc + UInt64.ofNat (value i.toNat)) (by omega) sum'
        rw [added, step, Nat.add_assoc, ← move] at rest
        rw [← rest]
        simp only [enough, decide_true, SolanaM.require, ↓reduceIte, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
      · have wraps : ¬ acc + UInt64.ofNat (value i.toNat) ≥ acc := fun h => by
          have := UInt64.le_iff_toNat_le.mp h
          rw [UInt64.toNat_add, val] at this
          have := acc.toNat_lt
          omega
        rw [ite_eq_right (by omega)]
        simp only [wraps, decide_false, SolanaM.require, Bool.false_eq_true, ↓reduceIte, Bind.bind, SolanaM.bind,
          SolanaM.fail]
  simpa using all _ 0 count 0 rfl (by simp)

theorem sumWords_run {s : SvmState} {word size count : UInt64} (value : Nat → Nat)
    (read : ∀ i : UInt64, i.toNat < count.toNat → loadU64 (word + i * size) 0 s =
      .ok (UInt64.ofNat (value i.toNat)) s ∧ value i.toNat < 2 ^ 64) {out : UInt64} {s' : SvmState}
    (run : sumWords word size count 0 s = .ok out s') :
    s' = s ∧ out.toNat = ((List.range count.toNat).map value).sum := by
  rw [sumWords_eq value read] at run
  split at run
  · next fits =>
    cases run
    exact ⟨rfl, UInt64.toNat_ofNat_of_lt' fits⟩
  · cases run

private theorem writeWords_append (p : Ptr) : ∀ (ws₁ ws₂ : Contract.Words) (s : SvmState),
    Contract.writeWords p s (ws₁ ++ ws₂) = Contract.writeWords p (Contract.writeWords p s ws₁) ws₂
  | [], _, _ => rfl
  | _ :: ws, ws₂, _ => writeWords_append p ws ws₂ _

/-- Zeros for the words `from_ .. from_ + n`. -/
private def zeros (from_ n : Nat) : Contract.Words :=
  (List.range' from_ n).map fun k => (UInt64.ofNat (8 * k), 0)

private theorem zeroBlocks_run (p blocks : UInt64) : ∀ (k : Nat) (i : UInt64) (s : SvmState),
    i.toNat + k = blocks.toNat → zeroBlocks p i blocks s =
      .ok () (Contract.writeWords p s (zeros (8 * i.toNat) (8 * k)))
  | 0, i, s, sum => by
    rw [zeroBlocks, dite_eq_left (show i ≥ blocks from UInt64.le_iff_toNat_le.mpr (by omega))]
    rfl
  | k + 1, i, s, sum => by
    have more : ¬ i ≥ blocks := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
    have at_ : ∀ c, p + UInt64.ofNat (8 * (8 * i.toNat + c)) = p + i * 64 + UInt64.ofNat (8 * c) := fun c => by
      rw [show 8 * (8 * i.toNat + c) = i.toNat * 64 + 8 * c by omega, UInt64.ofNat_add, UInt64.ofNat_mul,
        UInt64.ofNat_toNat, UInt64.add_assoc]
      rfl
    have step := next i blocks more
    have first : zeros (8 * i.toNat) (8 * (k + 1)) = zeros (8 * i.toNat) 8 ++ zeros (8 * (i + 1).toNat) (8 * k) := by
      unfold zeros
      rw [step, ← List.map_append, Nat.mul_succ, Nat.add_comm (8 * k), ← List.range'_append_1, Nat.mul_succ]
    rw [zeroBlocks, dite_eq_right more, first, writeWords_append, ← zeroBlocks_run p blocks k (i + 1) _ (by omega)]
    have eight : zeros (8 * i.toNat) 8 = (List.range 8).map fun c => (UInt64.ofNat (8 * (8 * i.toNat + c)), 0) := by
      unfold zeros
      rw [List.range'_eq_map_range, List.map_map]
      rfl
    rw [eight]
    simp only [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, List.map_cons, List.map_nil, Contract.writeWords, at_]
    rfl

private theorem zeroRest_run (p words : UInt64) : ∀ (k : Nat) (i : UInt64) (s : SvmState),
    i.toNat + k = words.toNat → zeroRest p i words s = .ok () (Contract.writeWords p s (zeros i.toNat k))
  | 0, i, s, sum => by
    rw [zeroRest, dite_eq_left (show i ≥ words from UInt64.le_iff_toNat_le.mpr (by omega))]
    rfl
  | k + 1, i, s, sum => by
    have more : ¬ i ≥ words := fun h => by have := UInt64.le_iff_toNat_le.mp h; omega
    have at_ : i * 8 = UInt64.ofNat (8 * i.toNat) := by
      rw [UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.mul_comm]
      rfl
    rw [zeroRest, dite_eq_right more, zeros, List.range'_succ, List.map_cons, Contract.writeWords, ← at_,
      ← next i words more]
    exact (CheckedDispatch.bind_ok (m := storeU64 p (i * 8) 0) rfl).trans (zeroRest_run p words k (i + 1) _
      (by rw [next i words more]; omega))

theorem zeroWords_run (words : UInt64) (p : Ptr) (s : SvmState) :
    zeroWords p words s = .ok () (Contract.writeWords p s
      ((List.range words.toNat).map fun k => (UInt64.ofNat (8 * k), 0))) := by
  have small := words.toNat_lt
  have blocks : (words / 8).toNat = words.toNat / 8 := UInt64.toNat_div ..
  have rest : (words / 8 * 8).toNat = 8 * (words.toNat / 8) := by
    rw [UInt64.toNat_mul, blocks, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  unfold zeroWords
  rw [CheckedDispatch.bind_ok (zeroBlocks_run p (words / 8) (words / 8).toNat 0 s (Nat.zero_add _)),
    zeroRest_run p words (words.toNat - 8 * (words.toNat / 8)) _ _ (by omega), ← writeWords_append, blocks, rest]
  congr 2
  unfold zeros
  rw [← List.map_append, List.range_eq_range', show 8 * (0 : UInt64).toNat = 0 from rfl]
  congr 1
  have := List.range'_append_1 (s := 0) (m := 8 * (words.toNat / 8)) (n := words.toNat - 8 * (words.toNat / 8))
  rwa [Nat.zero_add, show 8 * (words.toNat / 8) + (words.toNat - 8 * (words.toNat / 8)) = words.toNat by omega] at this

end LeanSVM.Verify.PassedWalk

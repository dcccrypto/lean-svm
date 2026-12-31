/-
  A list cut into blocks, so that a lookup costs the kernel at most `64 + n / 64` steps. An `Array` is a list to
  the kernel: `a[i]?` walks `i` entries, and a certificate looks its nodes up at every node (lean-svm#173).
-/

set_option autoImplicit false

namespace LeanSVM.Compiler

/-- Every block but the last has 64 entries, and the last at most 64. -/
def fullBlocks {α : Type} : List (List α) → Bool
  | [] => true
  | [b] => b.length ≤ 64
  | b :: c :: rest => b.length == 64 && fullBlocks (c :: rest)

structure NodeTable (α : Type) where
  blocks : List (List α)
  full : fullBlocks blocks = true

namespace NodeTable

variable {α : Type}

def toList (t : NodeTable α) : List α := t.blocks.flatten

def get? (t : NodeTable α) (i : Nat) : Option α := (t.blocks[i / 64]?).bind (·[i % 64]?)

private theorem get?_blocks : ∀ (bs : List (List α)), fullBlocks bs = true → ∀ i,
    (bs[i / 64]?).bind (·[i % 64]?) = bs.flatten[i]?
  | [], _, i => by simp
  | [b], h, i => by
    have hb : b.length ≤ 64 := by simpa [fullBlocks] using h
    by_cases hi : i < 64
    · simp [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    · have : i / 64 ≠ 0 := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero this
      simp only [hk, List.getElem?_cons_succ, List.getElem?_nil, Option.bind_none, List.flatten_cons,
        List.flatten_nil, List.append_nil]
      exact (List.getElem?_eq_none (by omega)).symm
  | b :: c :: rest, h, i => by
    simp only [fullBlocks, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hi : i < 64
    · rw [List.flatten_cons, List.getElem?_append_left (by omega)]
      simp [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    · have ih := get?_blocks (c :: rest) h.2 (i - 64)
      have hq : i / 64 = (i - 64) / 64 + 1 := by omega
      have hr : i % 64 = (i - 64) % 64 := by omega
      rw [List.flatten_cons, List.getElem?_append_right (by omega), h.1, hq, hr, List.getElem?_cons_succ]
      exact ih

theorem get?_eq_toList (t : NodeTable α) (i : Nat) : t.get? i = t.toList[i]? := get?_blocks t.blocks t.full i

instance : GetElem (NodeTable α) Nat α (fun t i => i < t.toList.length) := ⟨fun t i h => t.toList[i]⟩

instance : GetElem? (NodeTable α) Nat α (fun t i => i < t.toList.length) where
  getElem? t i := t.get? i
  getElem! t i := (t.get? i).getD default

instance : LawfulGetElem (NodeTable α) Nat α (fun t i => i < t.toList.length) where
  getElem?_def t i _ := by
    show t.get? i = _
    rw [get?_eq_toList]
    split
    · rename_i h; exact List.getElem?_eq_getElem h
    · rename_i h; exact List.getElem?_eq_none (Nat.le_of_not_lt h)
  getElem!_def t i := by
    show (t.get? i).getD default = match t.get? i with | some e => e | none => default
    cases t.get? i <;> rfl

theorem getElem?_eq_toList (t : NodeTable α) (i : Nat) : t[i]? = t.toList[i]? := get?_eq_toList t i

@[simp] theorem getElem_eq_toList (t : NodeTable α) (i : Nat) (h : i < t.toList.length) :
    t[i]'h = t.toList[i] := rfl

theorem mem_of_getElem? {t : NodeTable α} {i : Nat} {a : α} (h : t[i]? = some a) : a ∈ t.toList :=
  List.mem_of_getElem? ((getElem?_eq_toList t i).symm.trans h)

/-- The number of entries, counted by blocks. -/
def size (t : NodeTable α) : Nat := go t.blocks
where go : List (List α) → Nat
  | [] => 0
  | [b] => b.length
  | _ :: rest => 64 + go rest

private theorem size_go : ∀ (bs : List (List α)), fullBlocks bs = true → size.go bs = bs.flatten.length
  | [], _ => rfl
  | [b], _ => by simp [size.go]
  | b :: c :: rest, h => by
    simp only [fullBlocks, Bool.and_eq_true, beq_iff_eq] at h
    rw [size.go, size_go (c :: rest) h.2, List.flatten_cons (l := b), List.length_append, h.1]
    exact fun nil => nomatch nil

theorem size_eq_length (t : NodeTable α) : t.size = t.toList.length := size_go t.blocks t.full

/-- Cut `l` into blocks of 64. `fuel` only has to reach the length. -/
def cut : Nat → List α → List (List α)
  | 0, l => [l]
  | fuel + 1, l => if l.length ≤ 64 then [l] else l.take 64 :: cut fuel (l.drop 64)

private theorem cut_spec : ∀ (fuel : Nat) (l : List α), l.length ≤ fuel →
    fullBlocks (cut fuel l) = true ∧ (cut fuel l).flatten = l
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
    subst this
    exact ⟨rfl, rfl⟩
  | fuel + 1, l, h => by
    unfold cut
    split
    · rename_i hl
      exact ⟨by simpa [fullBlocks] using hl, by simp⟩
    · rename_i hl
      have ih := cut_spec fuel (l.drop 64) (by simp only [List.length_drop]; omega)
      refine ⟨?_, by rw [List.flatten_cons, ih.2, List.take_append_drop]⟩
      have len : (l.take 64).length = 64 := by rw [List.length_take]; omega
      match hc : cut fuel (l.drop 64), ih.1 with
      | [], _ => simp only [fullBlocks, len, Nat.le_refl, decide_true]
      | c :: rest, full => simp only [fullBlocks, len, beq_self_eq_true, full, Bool.and_self]

def ofList (l : List α) : NodeTable α := ⟨cut l.length l, (cut_spec l.length l (Nat.le_refl _)).1⟩

@[simp] theorem toList_ofList (l : List α) : (ofList l).toList = l := (cut_spec l.length l (Nat.le_refl _)).2

def ofArray (a : Array α) : NodeTable α := ofList a.toList

instance : Coe (Array α) (NodeTable α) := ⟨ofArray⟩

@[simp] theorem toList_ofArray (a : Array α) : (ofArray a).toList = a.toList := toList_ofList _

@[simp] theorem getElem?_ofArray (a : Array α) (i : Nat) : (ofArray a)[i]? = a[i]? := by
  rw [getElem?_eq_toList, toList_ofArray, Array.getElem?_toList]

theorem lt_size_of_getElem? {t : NodeTable α} {i : Nat} {a : α} (h : t[i]? = some a) : i < t.size := by
  rw [size_eq_length]
  exact (List.getElem?_eq_some_iff.mp ((getElem?_eq_toList t i).symm.trans h)).1

def all (t : NodeTable α) (p : α → Bool) : Bool := t.toList.all p

end NodeTable
end LeanSVM.Compiler

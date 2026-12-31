/-
  LeanSVM.Compiler.NatTrie
  A binary trie on `Nat` keys for the tables of certificates.
-/

set_option autoImplicit false

namespace LeanSVM.Compiler.OptimizeProofs

/-- A binary trie on `Nat` keys. A certificate writes it as a literal, so the kernel finds a value
    by its number without walking a list. -/
inductive NatTrie (α : Type) where
  | leaf
  | node (here : Option α) (even odd : NatTrie α)
  deriving Repr, Inhabited

namespace NatTrie
variable {α : Type}

def get : NatTrie α → Nat → Option α
  | .leaf, _ => none
  | .node h e o, k => if k == 0 then h else if k % 2 == 0 then get e (k / 2) else get o (k / 2)

/-- `p key value` for every value of the trie, whose keys are `k + scale * i`. -/
def all (p : Nat → α → Bool) : NatTrie α → Nat → Nat → Bool
  | .leaf, _, _ => true
  | .node h e o, k, scale =>
    (match h with | some x => p k x | none => true) && all p e k (2 * scale) && all p o (k + scale) (2 * scale)

/-- Producer only. -/
def insert (x : α) : Nat → Nat → NatTrie α → NatTrie α
  | 0, _, t => t
  | fuel + 1, k, t =>
    let (h, e, o) := match t with | .leaf => (none, .leaf, .leaf) | .node h e o => (h, e, o)
    if k == 0 then .node (some x) e o
    else if k % 2 == 0 then .node h (insert x fuel (k / 2) e) o
    else .node h e (insert x fuel (k / 2) o)

theorem get_insert (x : α) (fuel k : Nat) (t : NatTrie α) (j : Nat) (hk : k < fuel) :
    (t.insert x fuel k).get j = if j = k then some x else t.get j := by
  induction fuel generalizing k t j with
  | zero => omega
  | succ n ih =>
    have hget : ∀ (h : Option α) (e o : NatTrie α) (i : Nat),
        (NatTrie.node h e o).get i =
          if i = 0 then h else if i % 2 = 0 then e.get (i / 2) else o.get (i / 2) := by
      intro h e o i; simp [NatTrie.get]
    have hleaf : ∀ i, (NatTrie.leaf : NatTrie α).get i = none := fun _ => rfl
    by_cases h0 : k = 0
    · subst h0
      cases t <;> simp only [NatTrie.insert, BEq.rfl, ↓reduceIte, hget, hleaf] <;>
        by_cases hj : j = 0 <;> simp [hj]
    · have hlt : k / 2 < n := by omega
      by_cases h2 : k % 2 = 0 <;> cases t <;>
        simp only [NatTrie.insert, beq_iff_eq, h0, h2, ↓reduceIte, hget, hleaf, ih _ _ _ hlt] <;>
        by_cases hj : j = 0 <;> by_cases hj2 : j % 2 = 0 <;> by_cases hh : j / 2 = k / 2 <;>
        first
          | (have : j = k := by omega
             simp [this, h0, h2]; done)
          | (have : j ≠ k := by omega
             simp [this, hj, hj2, hh, Ne.symm h0]; done)
          | (exfalso; omega)

/-- The values of `l` by their keys. From the right, so that the first entry of a key stays, as in `find?`. -/
def ofList {β : Type} (key : β → Nat) (val : β → α) (l : List β) : NatTrie α :=
  l.foldr (fun b t => t.insert (val b) (key b + 1) (key b)) .leaf

theorem get_ofList {β : Type} (key : β → Nat) (val : β → α) (l : List β) (i : Nat) :
    (ofList key val l).get i = (l.find? fun b => key b == i).map val := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    unfold ofList at *
    rw [List.foldr_cons, get_insert _ _ _ _ _ (Nat.lt_succ_self _), List.find?_cons]
    by_cases h : i = key b
    · simp [h]
    · simp [h, beq_false_of_ne (Ne.symm h), ih]

theorem all_get {p : Nat → α → Bool} (t : NatTrie α) (k scale i : Nat) (x : α)
    (hAll : all p t k scale = true) (hGet : t.get i = some x) : p (k + scale * i) x = true := by
  induction t generalizing k scale i with
  | leaf => cases hGet
  | node h e o ihe iho =>
    unfold all at hAll
    simp only [Bool.and_eq_true] at hAll
    unfold get at hGet
    by_cases h0 : i = 0
    · subst h0
      simp only [BEq.rfl, ↓reduceIte] at hGet
      subst hGet
      simpa using hAll.1.1
    · by_cases h2 : i % 2 = 0
      · simp only [beq_iff_eq, h0, h2, ↓reduceIte] at hGet
        have := ihe k (2 * scale) (i / 2) hAll.1.2 hGet
        have he : 2 * scale * (i / 2) = scale * i := by
          rw [Nat.mul_comm 2 scale, Nat.mul_assoc]; congr 1; omega
        rwa [he] at this
      · simp only [beq_iff_eq, h0, h2, ↓reduceIte] at hGet
        have := iho (k + scale) (2 * scale) (i / 2) hAll.2 hGet
        have he : k + scale + 2 * scale * (i / 2) = k + scale * i := by
          have h1 : i = 2 * (i / 2) + 1 := by omega
          conv => rhs; rw [h1, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm scale 2]
          omega
        rwa [he] at this

/-- A check of a whole trie from checks of its two halves, so that a certificate splits it into
theorems. -/
theorem all_node {p : Nat → α → Bool} {h : Option α} {e o : NatTrie α} {k scale : Nat}
    (hh : (match h with | some x => p k x | none => true) = true)
    (he : all p e k (2 * scale) = true) (ho : all p o (k + scale) (2 * scale) = true) :
    all p (.node h e o) k scale = true := by
  unfold all
  rw [hh, he, ho]
  rfl

end NatTrie

end LeanSVM.Compiler.OptimizeProofs

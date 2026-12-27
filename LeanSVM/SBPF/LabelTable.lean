/-
  LeanSVM.SBPF.LabelTable (`lean-svm#173`): label positions in a search tree on numbers, for the kernel.

  A label list is searched by comparing names, and one comparison of two names takes the kernel a step per
  byte. The checks of a certificate look a label up for each jump, in a list with the labels of the whole
  program. Here each name becomes a number once and the numbers are compared, which the kernel does natively.
-/
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.SBPF.LabelTable

/-- A number for a list of bytes, different for different lists. -/
def byteCode : List UInt8 → Nat
  | [] => 0
  | b :: rest => Nat.add (Nat.add b.toNat 1) (Nat.mul 257 (byteCode rest))

theorem byteCode_injective : ∀ a b : List UInt8, byteCode a = byteCode b → a = b
  | [], [], _ => rfl
  | [], c :: _, h => by simp only [byteCode, Nat.add_eq, Nat.mul_eq] at h; omega
  | c :: _, [], h => by simp only [byteCode, Nat.add_eq, Nat.mul_eq] at h; omega
  | c :: a, d :: b, h => by
    simp only [byteCode, Nat.add_eq, Nat.mul_eq] at h
    have hc := c.toNat_lt
    have hd := d.toNat_lt
    have h1 : c.toNat = d.toNat := by omega
    have h2 : byteCode a = byteCode b := by omega
    rw [UInt8.toNat_inj.mp h1, byteCode_injective a b h2]

/-- A number for a name, different for different names. -/
def nameKey (name : String) : Nat := byteCode name.toByteArray.data.toList

theorem nameKey_injective {a b : String} (h : nameKey a = nameKey b) : a = b :=
  String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (byteCode_injective _ _ h)))

/-- A search tree on numbers. It is not balanced: the last characters of a name weigh most in its number, so
    the labels of a program come in no order. -/
inductive Table where
  | leaf
  | node (left : Table) (key pos : Nat) (right : Table)
  deriving Inhabited

def Table.find : Table → Nat → Option Nat
  | .leaf, _ => none
  | .node left key pos right, x =>
    bif Nat.blt x key then left.find x else bif Nat.blt key x then right.find x else some pos

def Table.insert (x q : Nat) : Table → Table
  | .leaf => .node .leaf x q .leaf
  | .node left key pos right =>
    bif Nat.blt x key then .node (left.insert x q) key pos right
    else bif Nat.blt key x then .node left key pos (right.insert x q)
    else .node left key q right

private theorem blt_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]

theorem Table.find_insert (t : Table) (x q y : Nat) :
    (t.insert x q).find y = if y = x then some q else t.find y := by
  induction t with
  | leaf =>
    simp only [Table.insert, Table.find, blt_decide, Bool.cond_decide]
    repeat' split
    all_goals first | rfl | omega
  | node left key pos right ihl ihr =>
    simp only [Table.insert, blt_decide, Bool.cond_decide]
    split
    · simp only [Table.find, blt_decide, Bool.cond_decide, ihl]
      repeat' split
      all_goals first | rfl | omega
    · split
      · simp only [Table.find, blt_decide, Bool.cond_decide, ihr]
        repeat' split
        all_goals first | rfl | omega
      · simp only [Table.find, blt_decide, Bool.cond_decide]
        repeat' split
        all_goals first | rfl | omega

/-- The position of a name. -/
def Table.lookup (t : Table) (name : String) : Option Nat := t.find (nameKey name)

/-- The labels of a list added to a table that keeps the first position of each. The search before each step
    makes the kernel evaluate the path that the step changes, so that no long chain of steps is left over. -/
def collect : List (String × Nat) → Table → Table
  | [], t => t
  | (name, pos) :: rest, t =>
    match t.find (nameKey name) with
    | some _ => collect rest t
    | none => collect rest (t.insert (nameKey name) pos)

def ofLabels (labels : List (String × Nat)) : Table := collect labels .leaf

private theorem lookup_collect (labels : List (String × Nat)) (t : Table) (name : String) :
    (collect labels t).lookup name =
      (t.lookup name).or ((labels.find? (fun entry => entry.1 == name)).map (·.2)) := by
  induction labels generalizing t with
  | nil => simp only [collect, List.find?_nil, Option.map_none, Option.or_none]
  | cons entry rest ih =>
    obtain ⟨other, pos⟩ := entry
    simp only [collect]
    by_cases same : other = name
    · subst same
      have first : ((other, pos) :: rest).find? (fun entry => entry.1 == other) = some (other, pos) :=
        List.find?_cons_of_pos (by simp)
      rw [first]
      split
      · rename_i found
        rw [ih]
        simp only [Table.lookup, found, Option.some_or]
      · rename_i missing
        rw [ih]
        simp only [Table.lookup, Table.find_insert, missing, ↓reduceIte, Option.some_or, Option.none_or,
          Option.map_some]
    · have skip : ((other, pos) :: rest).find? (fun entry => entry.1 == name) =
          rest.find? (fun entry => entry.1 == name) :=
        List.find?_cons_of_neg (by simpa using same)
      have apart : ¬ nameKey name = nameKey other := fun h => same (nameKey_injective h).symm
      rw [skip]
      split
      · rw [ih]
      · rw [ih]
        simp only [Table.lookup, Table.find_insert, if_neg apart]

/-- The table gives what a search of the list gives. -/
theorem lookup_ofLabels (labels : List (String × Nat)) (name : String) :
    (ofLabels labels).lookup name = (labels.find? (fun entry => entry.1 == name)).map (·.2) := by
  rw [ofLabels, lookup_collect]
  exact Option.none_or

/-- No name of the list is in the table or occurs twice in the list. -/
def allNew : List String → Table → Bool
  | [], _ => true
  | name :: rest, t =>
    match t.find (nameKey name) with
    | some _ => false
    | none => allNew rest (t.insert (nameKey name) 0)

theorem nodup_of_allNew : ∀ (names : List String) (t : Table), allNew names t = true →
    names.Nodup ∧ ∀ name ∈ names, t.lookup name = none
  | [], _, _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | name :: rest, t, h => by
    simp only [allNew] at h
    split at h
    · cases h
    · rename_i missing
      obtain ⟨distinct, new⟩ := nodup_of_allNew rest _ h
      have apart : ∀ other ∈ rest, ¬ nameKey other = nameKey name ∧ t.lookup other = none := by
        intro other hmem
        have hnew := new other hmem
        simp only [Table.lookup, Table.find_insert] at hnew
        split at hnew
        · cases hnew
        · rename_i hne
          exact ⟨hne, hnew⟩
      refine ⟨List.nodup_cons.mpr ⟨fun hmem => (apart name hmem).1 rfl, distinct⟩, fun other hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact missing
      · exact (apart other hmem).2

end LeanSVM.SBPF.LabelTable

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.LabelTable."

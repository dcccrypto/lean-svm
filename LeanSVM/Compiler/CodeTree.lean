/-
  LeanSVM.Compiler.CodeTree (`lean-svm#173`): the generated code, for the kernel.

  In the kernel an `Array` is a list: `code[i]?`, `code.size` and `findLabelIdx code` all walk it, so
  a check that visits every instruction takes time and memory quadratic in the code. The checks read
  the code through a tree and a table of its labels instead. `get_build` and `findIn_labelsOf` say that
  both give what the array gives.
-/
import LeanSVM.SBPF.IsaSemantics
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.CodeTree

open LeanSVM.SBPF LeanSVM.Compiler.Proofs

inductive Tree (α : Type) where
  | leaf (xs : List α)
  | node (n : Nat) (left right : Tree α)

variable {α : Type}

def Tree.get : Tree α → Nat → Option α
  | .leaf xs, i => xs[i]?
  | .node n left right, i => bif Nat.blt i n then left.get i else right.get (i - n)

/-- A tree of depth `depth` over `xs`. -/
def build : Nat → List α → Tree α
  | 0, xs => .leaf xs
  | depth + 1, xs =>
    let n := xs.length / 2
    .node n (build depth (xs.take n)) (build depth (xs.drop n))

theorem get_build (depth : Nat) (xs : List α) (i : Nat) : (build depth xs).get i = xs[i]? := by
  induction depth generalizing xs i with
  | zero => rfl
  | succ depth ih =>
    simp only [build, Tree.get, ih]
    cases h : Nat.blt i (xs.length / 2) with
    | true =>
      have hi : i < xs.length / 2 := by simpa [Nat.blt_eq] using h
      rw [Bool.cond_true, List.getElem?_take_of_lt hi]
    | false =>
      have hi : xs.length / 2 ≤ i := by
        have := h
        simp only [← Bool.not_eq_true, Nat.blt_eq, Nat.not_lt] at this
        exact this
      rw [Bool.cond_false, List.getElem?_drop, Nat.add_sub_cancel' hi]

/-- The values of a tree in order, then `rest`. -/
def Tree.flat : Tree α → List α → List α
  | .leaf xs, rest => xs ++ rest
  | .node _ left right, rest => left.flat (right.flat rest)

/-- The number of values, by the numbers in the nodes. -/
def Tree.size : Tree α → Nat
  | .leaf xs => xs.length
  | .node n _ right => n + right.size

/-- Every node has the number of values of its left side. -/
def Tree.sized : Tree α → Bool
  | .leaf _ => true
  | .node n left right => Nat.beq left.size n && left.sized && right.sized

/-- The list of a node from the lists of its sides, for a certificate that proves them apart. -/
theorem Tree.flat_node {n : Nat} {left right : Tree α} {rest mid all : List α}
    (hr : right.flat rest = mid) (hl : left.flat mid = all) : (Tree.node n left right).flat rest = all := by
  rw [Tree.flat, hr, hl]

theorem Tree.flat_append (t : Tree α) (rest : List α) : t.flat rest = t.flat [] ++ rest := by
  induction t generalizing rest with
  | leaf xs => simp only [Tree.flat, List.append_nil]
  | node n left right ihl ihr =>
    simp only [Tree.flat]
    rw [ihl, ihr, ihl (right.flat []), List.append_assoc]

theorem Tree.size_eq (t : Tree α) (h : t.sized = true) : t.size = (t.flat []).length := by
  induction t with
  | leaf xs => simp only [Tree.size, Tree.flat, List.append_nil]
  | node n left right ihl ihr =>
    simp only [Tree.sized, Bool.and_eq_true] at h
    simp only [Tree.size, Tree.flat]
    rw [Tree.flat_append, List.length_append, ← ihl h.1.2, ← ihr h.2, Nat.eq_of_beq_eq_true h.1.1]

/-- A tree with the right numbers reads what its list reads. -/
theorem Tree.get_flat (t : Tree α) (h : t.sized = true) (i : Nat) : t.get i = (t.flat [])[i]? := by
  induction t generalizing i with
  | leaf xs => simp only [Tree.get, Tree.flat, List.append_nil]
  | node n left right ihl ihr =>
    simp only [Tree.sized, Bool.and_eq_true] at h
    have hn : (left.flat []).length = n := (left.size_eq h.1.2).symm.trans (Nat.eq_of_beq_eq_true h.1.1)
    simp only [Tree.get, Tree.flat]
    rw [Tree.flat_append, ihl h.1.2, ihr h.2]
    cases hb : Nat.blt i n with
    | true =>
      have hi : i < n := by simpa [Nat.blt_eq] using hb
      rw [Bool.cond_true, List.getElem?_append_left (hn ▸ hi)]
    | false =>
      have hi : n ≤ i := by
        have := hb
        simp only [← Bool.not_eq_true, Nat.blt_eq, Nat.not_lt] at this
        exact this
      rw [Bool.cond_false, List.getElem?_append_right (hn ▸ hi), hn]

/-- The labels of the code from position `i` on, with their positions. -/
def labelsFrom : Nat → List Insn → List (String × Nat)
  | _, [] => []
  | i, .label name :: rest => (name, i) :: labelsFrom (i + 1) rest
  | i, _ :: rest => labelsFrom (i + 1) rest

/-- The position of the first label called `name`. -/
def findIn (table : List (String × Nat)) (name : String) : Option Nat :=
  (table.find? (fun entry => entry.1 == name)).map (·.2)

theorem findIn_labelsFrom (name : String) (code : List Insn) (i : Nat) :
    findIn (labelsFrom i code) name = (findLabelList name code).map (· + i) := by
  induction code generalizing i with
  | nil => rfl
  | cons insn rest ih =>
    have shift : (findLabelList name rest).map (· + (i + 1)) =
        ((findLabelList name rest).map (· + 1)).map (· + i) := by
      cases findLabelList name rest with
      | none => rfl
      | some k =>
        simp only [Option.map_some, Option.some.injEq]
        omega
    cases insn
    case label other =>
      simp only [labelsFrom, findLabelList, findIn, List.find?_cons]
      cases h : other == name with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (ih (i + 1)).trans shift
    all_goals
      simp only [labelsFrom, findLabelList]
      exact (ih (i + 1)).trans shift

theorem findIn_labelsOf (code : Array Insn) (name : String) :
    findIn (labelsFrom 0 code.toList) name = findLabelIdx code name := by
  rw [findIn_labelsFrom]
  unfold findLabelIdx
  cases findLabelList name code.toList
  all_goals rfl

end LeanSVM.Compiler.CodeTree

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.CodeTree."

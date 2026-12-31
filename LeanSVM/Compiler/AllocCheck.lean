/-
  LeanSVM.Compiler.AllocCheck (lean-svm#173): the static bound on the bytes `stackAlloc` takes.

  `checkAllocBound p maxDepth` computes, for every block of every function, the most bytes taken from that block to
  the function's return, callees included, and checks one inequality per block. An `alloc` on a loop or behind a
  recursion has no solution, so the same inequalities refuse it. `AllocBound` proves the bound.
-/
import LeanSVM.Compiler.ProgramRefinement
import Std.Data.HashMap

set_option autoImplicit false

namespace LeanSVM.Compiler.AllocBound

open LeanSVM.Compiler ProgramRefinement

/-! ## The check -/

/-- `need[b]`: the most bytes taken from block `b` to the return of its function, callees included. -/
structure AllocCert where
  entry : Array Nat
  helpers : List (String × Array Nat)
  deriving DecidableEq, Repr, Inhabited

def AllocCert.helper (cert : AllocCert) (lbl : String) : Array Nat :=
  (cert.helpers.lookup lbl).getD #[]

/-- The bytes a whole call of the helper `lbl` takes. -/
def AllocCert.whole (cert : AllocCert) (lbl : String) : Nat :=
  (cert.helper lbl).getD 0 0

def stmtBytes (cert : AllocCert) : Stmt → Nat
  | .alloc _ size => size.toInt.toNat
  | .call _ lbl _ => cert.whole lbl
  | .callTagWord _ _ lbl _ => cert.whole lbl
  | _ => 0

def stmtsBytes (cert : AllocCert) : List Stmt → Nat
  | [] => 0
  | s :: ss => stmtBytes cert s + stmtsBytes cert ss

def targets : Term → List BlockId
  | .jmp t _ => [t]
  | .br _ t _ e _ => [t, e]
  | .brCmp _ _ _ t _ e _ => [t, e]
  | .brCmpImm _ _ _ t _ e _ => [t, e]
  | .ret _ => []
  | .retTagWord _ _ => []
  | .unreach => []

/-- The largest need among the successors of a block. -/
def after (need : Array Nat) : List BlockId → Nat
  | [] => 0
  | t :: ts => max (need.getD t 0) (after need ts)

/-- `after` with the need of a block as a function. -/
def afterWith (need : BlockId → Nat) : List BlockId → Nat
  | [] => 0
  | t :: ts => max (need t) (afterWith need ts)

def blockNeed (cert : AllocCert) (need : Array Nat) (b : Block) : Nat :=
  stmtsBytes cert b.stmts.toList + after need (targets b.term)

def stmtOk (p : Program) : Stmt → Bool
  | .alloc _ size => decide (0 ≤ size.toInt)
  | .call _ lbl _ => (findHelper? p.helpers.toList lbl).isSome
  | .callTagWord _ _ lbl _ => (findHelper? p.helpers.toList lbl).isSome
  | _ => true

/- The kernel reads `need[b]` by walking the array as a list, for every block and every successor of it: for a
large function that was most of the time and memory of the check. It looks a block up in a table by its number. -/

def needTable (need : Array Nat) : OptimizeProofs.NatTrie Nat :=
  .ofList (·.2) (·.1) need.toList.zipIdx

def checkFunc (p : Program) (cert : AllocCert) (need : Array Nat) (f : Func) : Bool :=
  let table := needTable need
  let at_ : BlockId → Nat := fun b => (table.get b).getD 0
  f.blocks.toList.all fun b =>
    b.stmts.toList.all (stmtOk p) &&
      decide (stmtsBytes cert b.stmts.toList + afterWith at_ (targets b.term) ≤ at_ b.id)

private theorem find_zipIdx (l : List Nat) (k i : Nat) :
    ((l.zipIdx k).find? fun p => p.2 == i).map (·.1) = if k ≤ i then l[i - k]? else none := by
  induction l generalizing k with
  | nil => simp only [List.zipIdx_nil, List.find?_nil, Option.map_none, List.getElem?_nil, ite_self]
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.find?_cons]
    by_cases h : i = k
    · subst h
      simp
    · rw [beq_false_of_ne (Ne.symm h)]
      dsimp only
      rw [ih]
      by_cases hk : k ≤ i
      · have : i - k = (i - (k + 1)) + 1 := by omega
        rw [ite_eq_left hk, ite_eq_left (show k + 1 ≤ i by omega), this, List.getElem?_cons_succ]
      · rw [ite_eq_right hk, ite_eq_right (by omega)]

theorem needTable_get (need : Array Nat) (i : Nat) : ((needTable need).get i).getD 0 = need.getD i 0 := by
  rw [needTable, OptimizeProofs.NatTrie.get_ofList, find_zipIdx, ite_eq_left (Nat.zero_le _), Nat.sub_zero,
    Array.getElem?_toList, Array.getD_eq_getD_getElem?]

/-- The check as its parts read it. -/
theorem checkFunc_eq (p : Program) (cert : AllocCert) (need : Array Nat) (f : Func) :
    checkFunc p cert need f = f.blocks.toList.all fun b =>
      b.stmts.toList.all (stmtOk p) && decide (blockNeed cert need b ≤ need.getD b.id 0) := by

  have after_ : ∀ ts, afterWith (fun b => need.getD b 0) ts = after need ts := by
    intro ts
    induction ts with
    | nil => rfl
    | cons t ts ih => simp only [afterWith, after, ih]
  unfold checkFunc
  simp only [after_, needTable_get, blockNeed]
  rfl


/-- The frames of calls of depth up to `maxDepth` end here. -/
def frameTop (maxDepth : Nat) : Nat := 0x200000000 + 4096 * (maxDepth + 1)

/-- Where `alloc` buffers start: above the frames of 32 calls in every program, so that a pointer into a buffer
holds no private byte at any depth. -/
def floorTop (maxDepth : Nat) : Nat := frameTop (max maxDepth 32)

/-- The bytes between the floor and the cell. -/
def room (maxDepth : Nat) : Nat := 0x20003FFF8 - floorTop maxDepth

/-- The inequalities, and nothing else: the theorem below depends only on them. -/
def verifyAllocCert (p : Program) (maxDepth : Nat) (cert : AllocCert) : Bool :=
  decide (floorTop maxDepth ≤ 0x20003FFF8) &&
  checkFunc p cert cert.entry p.entry &&
  decide (cert.entry.getD 0 0 ≤ room maxDepth) &&
  p.helpers.toList.all fun h => checkFunc p cert (cert.helper h.labelPrefix) h

/-! ### Computing the certificate -/

private def roundFunc (cert : AllocCert) (cap : Nat) (f : Func) (need : Array Nat) : Array Nat :=
  f.blocks.foldl (init := need) fun need b =>
    let need := need ++ Array.replicate (b.id + 1 - need.size) 0
    need.setIfInBounds b.id (min cap (max (need.getD b.id 0) (blockNeed cert need b)))

def round (p : Program) (cap : Nat) (cert : AllocCert) : AllocCert :=
  { entry := roundFunc cert cap p.entry cert.entry
    helpers := p.helpers.toList.map fun h =>
      (h.labelPrefix, roundFunc cert cap h (cert.helper h.labelPrefix)) }

def rounds (p : Program) (cap : Nat) : Nat → AllocCert → AllocCert
  | 0, cert => cert
  | n + 1, cert => rounds p cap n (round p cap cert)

def blockCount (p : Program) : Nat :=
  p.helpers.foldl (init := p.entry.blocks.size) fun n h => n + h.blocks.size

/-- Without a loop or a recursion that allocates, a longest path visits each block at most once. -/
def computeAllocCert (p : Program) (maxDepth : Nat) : AllocCert :=
  rounds p (room maxDepth + 1) (blockCount p + 1) ⟨#[], []⟩

def checkAllocBound (p : Program) (maxDepth : Nat) : Bool :=
  verifyAllocCert p maxDepth (computeAllocCert p maxDepth)

/-- Why `checkAllocBound` refused. -/
def explainAllocBound (p : Program) (maxDepth : Nat) : Option String :=
  if checkAllocBound p maxDepth then none else
  let cert := computeAllocCert p maxDepth
  let next := round p (room maxDepth + 1) cert
  let funcs := (p.entry.name, cert.entry, next.entry) ::
    p.helpers.toList.map fun h => (h.name, cert.helper h.labelPrefix, next.helper h.labelPrefix)
  match funcs.find? (fun f => f.2.1 != f.2.2) with
  | some f => some s!"`{f.1}` allocates on a loop (lean-svm#258)"
  | none =>
    if floorTop maxDepth ≤ 0x20003FFF8 ∧ room maxDepth < cert.entry.getD 0 0 then
      let need := (rounds p (2 ^ 32) (blockCount p + 1) ⟨#[], []⟩).entry.getD 0 0
      some s!"`{p.entry.name}` may take {need} bytes of stack buffers, {room maxDepth} are free: buffers start \
        above the frames of {max maxDepth 32} nested calls, so that a pointer into one reaches no frame"
    else some "an `alloc` of a negative size, a call of a missing function, or calls too deep for a buffer region"

/-- The longest chain of calls from any function, after `checkCallGraph` has found no cycle. It is the depth of
`ReplayLayout.inferFrame`. -/
def callDepth (p : Program) : Nat :=
  let funcs := #[p.entry] ++ p.helpers
  let step := fun (depth : Std.HashMap String Nat) (f : Func) => f.blocks.foldl (init := 0) fun d b =>
    b.stmts.foldl (init := d) fun d s => match s with
      | .call _ lbl _ => max d (depth.getD lbl 0 + 1)
      | .callTagWord _ _ lbl _ => max d (depth.getD lbl 0 + 1)
      | _ => d
  let rounds := (List.range funcs.size).foldl (init := ({} : Std.HashMap String Nat)) fun depth _ =>
    p.helpers.foldl (init := depth) fun depth h => depth.insert h.labelPrefix (step depth h)
  p.helpers.foldl (init := step rounds p.entry) fun d h => max d (step rounds h)

def usesAlloc (p : Program) : Bool :=
  (#[p.entry] ++ p.helpers).any fun f => f.blocks.any fun b => b.stmts.any fun
    | .alloc _ _ => true
    | _ => false

/-- The gate of `certify`: why a program that uses `stackAlloc` is refused. `depth` is taken from the lowered program,
also when `p` is the optimised one: dropping a call must not give more room. -/
def allocGate (p : Program) (depth : Nat := callDepth p) : Option String :=
  if usesAlloc p then explainAllocBound p depth else none

end LeanSVM.Compiler.AllocBound

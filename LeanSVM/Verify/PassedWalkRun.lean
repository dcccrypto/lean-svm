import LeanSVM.Verify.PassedWalk

/-! The compiled form of a `Walk`. Table loops take numbers only, so one copy serves every walk. The two loops over
the passed accounts are written once per instance. -/
set_option autoImplicit false
namespace LeanSVM.Verify.PassedWalk
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler

theorem up {n i : UInt64} (h : ¬ i ≥ n) : (n - (i + 1)).toNat < (n - i).toNat := by
  have hlt : i.toNat < n.toNat := Nat.lt_of_not_ge fun hge => h (UInt64.le_iff_toNat_le.mpr hge)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have hn := n.toNat_lt
  have hadd : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hadd]
  omega

theorem down {left : UInt64} (h : ¬ 0 ≥ left) : (left - 1).toNat < left.toNat := by
  have pos : 0 < left.toNat := Nat.lt_of_not_ge fun le => h (UInt64.le_iff_toNat_le.mpr le)
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have le : (1 : UInt64) ≤ left := UInt64.le_iff_toNat_le.mpr pos
  rw [UInt64.toNat_sub_of_le _ _ le, h1]
  omega

/-! Each loop moves a pointer from record to record and counts down what is left, so a turn computes no address.
A certified loop takes at most five numbers. -/

/-- How many of `left` records have a used byte, `used` pointing at the first one. -/
def countUsed (used size left acc : UInt64) : SolanaM UInt64 := do
  if h : 0 ≥ left then return acc
  else
    let b ← loadU8 used
    countUsed (used + size) size (left - 1) (if b != 0 then acc + 1 else acc)
termination_by left.toNat
decreasing_by exact down h

/-- How many records are left at the first used one with this id, itself included, or 0. The id word is `gap` after
the used byte. -/
def findFrom (used size left gap id : UInt64) : SolanaM UInt64 := do
  if h : 0 ≥ left then return 0
  else
    if (← loadU8 used) == 0 then findFrom (used + size) size (left - 1) gap id
    else if (← loadU64 used gap) != id then findFrom (used + size) size (left - 1) gap id
    else return left
termination_by left.toNat
decreasing_by all_goals exact down h

/-- The first used record with this id, or `count`. -/
@[inline, dsl_unroll] def findId {n : Nat} (t : Table n) (first id : UInt64) : SolanaM UInt64 := do
  return t.count - (← findFrom (first + t.used) t.size t.count (t.id - t.used) id)

def sumWords (word size left acc : UInt64) : SolanaM UInt64 := do
  if h : 0 ≥ left then return acc
  else sumWords (word + size) size (left - 1) (← checkedAdd64 acc (← loadU64 word))
termination_by left.toNat
decreasing_by exact down h

/-- 64 bytes a turn. The pointer comes from `i`, so that the compiler can bound it in a stack buffer. -/
def zeroBlocks (p i blocks : UInt64) : SolanaM Unit := do
  if h : i ≥ blocks then return ()
  else
    let block := p + i * 64
    storeU64 block 0 0
    storeU64 block 8 0
    storeU64 block 16 0
    storeU64 block 24 0
    storeU64 block 32 0
    storeU64 block 40 0
    storeU64 block 48 0
    storeU64 block 56 0
    zeroBlocks p (i + 1) blocks
termination_by (blocks - i).toNat
decreasing_by exact up h

def zeroRest (p i words : UInt64) : SolanaM Unit := do
  if h : i ≥ words then return ()
  else
    storeU64 p (i * 8) 0
    zeroRest p (i + 1) words
termination_by (words - i).toNat
decreasing_by exact up h

@[inline, dsl_unroll] def zeroWords (p words : UInt64) : SolanaM Unit := do
  zeroBlocks p 0 (words / 8)
  zeroRest p (words / 8 * 8) words

/-! ### What the steps hand on, on the stack: state, last id, program id, the keys of `backRefs` -/

@[inline, dsl_unroll] def loadState (run : Ptr) : SolanaM State := do
  return ⟨← loadU64 run 0, ← loadU64 run 8, ← loadU64 run 16, ← loadU64 run 24⟩

/-- `irreducible` only for the elaborator: without it, checking an unrolled step whose `compute` cannot fail takes
    minutes. The compiler inlines it. -/
@[irreducible, inline] def saveState (run : Ptr) (s : State) : SolanaM Unit := do
  storeU64 run 0 s.a
  storeU64 run 8 s.b
  storeU64 run 16 s.c
  storeU64 run 24 s.d

/-- `x`, hidden from the elaborator for the reason given at `saveState`: what a step computes. -/
@[irreducible, inline] def hide {ρ : Type} (x : SolanaM ρ) : SolanaM ρ := x

theorem hide_eq {ρ : Type} (x : SolanaM ρ) : hide x = x := by unfold hide; rfl

/-! ### One passed account -/

variable {n : Nat} {len : UInt64} {la lr : Nat} {α γ δ ρ : Type}

/-- The checks of `passed`. `WellFormed` asks for `writable` and `owner := .program`. -/
@[inline, dsl_unroll] def checkPassed (spec : AccountSpec (Option (Fin n))) (acc pid : Ptr) : SolanaM Unit := do
  SolanaM.require ((← AccountView.lamports acc) != 0) spec.errLamports
  SolanaM.require (← AccountView.isWritable acc) spec.errWritable
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr acc) pid) spec.errOwner
  let size ← AccountView.dataLen acc
  SolanaM.require (size >= spec.minSize) spec.errSize
  match spec.exactSize with
  | none => pure ()
  | some l => SolanaM.require (size == l) spec.errSize
  match spec.tag with
  | none => pure ()
  | some (off, v) => SolanaM.require ((← loadU32 (AccountView.dataPtr acc) off) == v) spec.errTag

@[inline, dsl_unroll] def checkRefs : List (UInt64 × Fin n) → UInt64 → Ptr → Ptr → SolanaM Unit
  | [], _, _, _ => pure ()
  | (off, _) :: rest, at_, data, run => do
    SolanaM.require (← pubkeyEq (data + off) (← inputAddr (← loadU64 run at_) 32)) Err.invalidAccountData
    checkRefs rest (at_ + 8) data run

@[inline, dsl_unroll] def findRecord (w : Walk n len la lr α γ δ ρ) (acc first : Ptr) (id : UInt64) : SolanaM Ptr := do
  let j ← findId w.table first id
  SolanaM.require (j < w.table.count) w.errRecord
  let rec_ := first + j * w.table.size
  SolanaM.require (← pubkeyEq (rec_ + w.table.key) (AccountView.keyPtr acc)) w.errKey
  return rec_

/-- Pass 1: check the account, then fold. Writes only the stack. -/
@[inline, dsl_unroll] def lookBody (w : Walk n len la lr α γ δ ρ) (acc first run : Ptr) :
    SolanaM Unit := do
  let acc : AccountView ← inputAddr acc (88 + w.passed.minSize)
  AccountView.requireNonDup acc w.errDup
  checkPassed w.passed acc (← inputAddr (← loadU64 run 48) 32)
  let data ← inputAddr (AccountView.dataPtr acc) w.passed.minSize
  checkRefs w.backRefs 56 data run
  let id ← loadU64 data w.table.accId
  SolanaM.require ((← loadU64 run 32) < id) w.errOrder
  storeU64 run 32 id
  let rec_ ← findRecord w acc first id
  let r ← w.look.row.run rec_
  let g ← (w.look.acc r).run data
  let s ← (w.look.compute (← loadState run) g r).run
  saveState run s

/-- Pass 2: compute, then write the account, its record and the state. -/
@[inline, dsl_unroll] def writeBody (w : Walk n len la lr α γ δ ρ) (acc first run : Ptr) :
    SolanaM Unit := do
  let acc : AccountView ← inputAddr acc (88 + w.passed.minSize)
  AccountView.requireNonDup acc w.errDup
  let data ← inputAddr (AccountView.dataPtr acc) w.passed.minSize
  let rec_ ← findRecord w acc first (← loadU64 data w.table.accId)
  let r ← w.step.row.run rec_
  let g ← (w.step.acc r).run data
  let v ← hide (w.step.compute (← loadState run) g r).run
  (w.step.accWords v).emit data (pure ())
  (w.step.recWords v).emit rec_ (pure ())
  if w.step.clear v then zeroWords rec_ (w.table.size >>> 3)
  saveState run (w.step.next v)

/-! ### The whole call -/

@[inline, dsl_unroll] def saveKeys (slot : Fin n → AccountView) : List (UInt64 × Fin n) → UInt64 → Ptr → SolanaM Unit
  | [], _, _ => pure ()
  | (_, i) :: rest, at_, run => do
    storeU64 run at_ (AccountView.keyPtr (slot i))
    saveKeys slot rest (at_ + 8) run

/-- The sums, handed on one by one, so that no list exists at run time. -/
@[inline, dsl_unroll] def sumAll (first size count : UInt64) :
    List UInt64 → (List UInt64 → SolanaM Unit) → SolanaM Unit
  | [], k => k []
  | off :: rest, k => do
    let v ← sumWords (first + off) size count 0
    sumAll first size count rest fun l => k (v :: l)

/-- Everything but the two loops, which an instance passes in: `loop acc table run count i`. -/
@[inline, dsl_unroll] def main (w : Walk n len la lr α γ δ ρ)
    (loop₁ loop₂ : AccountView → Ptr → Ptr → UInt64 → UInt64 → SolanaM Unit)
    (clock : SolanaM UInt64) (input : Ptr) : SolanaM Unit :=
  withPrefixTrailing n input w.errDup fun cur => do
    let slot ← clock
    SolanaM.require (cur.ix.len >= len) Err.invalidInstructionData
    let a ← (guardedRead w.specs Err.invalidAccountData w.distinct w.read).run cur
    let count := cur.rest.count
    SolanaM.require (count <= w.max) w.errCount
    let head := AccountView.dataPtr (cur.slot w.table.acc)
    let first := head + w.table.first
    let used ← countUsed (first + w.table.used) w.table.size w.table.count 0
    SolanaM.require (used == count) w.errCount
    let run ← stackAlloc 120
    saveState run (w.start a slot)
    storeU64 run 32 0
    storeU64 run 48 cur.pid
    saveKeys cur.slot w.backRefs 56 run
    loop₁ cur.rest.start first run count 0
    let s ← (w.decide a (← loadState run)).run
    saveState run s
    loop₂ cur.rest.start first run count 0
    sumAll first w.table.size w.table.count w.sums fun sums => do
      (w.finish a (← loadState run) sums).emit head (pure ())

/-! ### The walk itself, with the loops over `w`. A compiled instance is proved equal to this. -/

def lookLoop (w : Walk n len la lr α γ δ ρ) (acc : AccountView) (first run : Ptr)
    (count i : UInt64) : SolanaM Unit := do
  if h : i ≥ count then return ()
  else
    lookBody w acc first run
    lookLoop w (← AccountView.nextPassed acc) first run count (i + 1)
termination_by (count - i).toNat
decreasing_by exact up h

def writeLoop (w : Walk n len la lr α γ δ ρ) (acc : AccountView) (first run : Ptr)
    (count i : UInt64) : SolanaM Unit := do
  if h : i ≥ count then return ()
  else
    writeBody w acc first run
    writeLoop w (← AccountView.nextPassed acc) first run count (i + 1)
termination_by (count - i).toNat
decreasing_by exact up h

/-- Any loop with the same unfolding equation is the walk's loop. -/
theorem loop_eq (body : AccountView → Ptr → Ptr → SolanaM Unit)
    (f g : AccountView → Ptr → Ptr → UInt64 → UInt64 → SolanaM Unit)
    (hf : ∀ acc first run count i, f acc first run count i =
      if i ≥ count then Pure.pure () else body acc first run >>= fun _ =>
        AccountView.nextPassed acc >>= fun nxt => f nxt first run count (i + 1))
    (hg : ∀ acc first run count i, g acc first run count i =
      if i ≥ count then Pure.pure () else body acc first run >>= fun _ =>
        AccountView.nextPassed acc >>= fun nxt => g nxt first run count (i + 1)) : f = g := by
  funext acc first run count i
  induction h : (count - i).toNat using Nat.strongRecOn generalizing i acc with
  | _ m ih =>
    rw [hf, hg]
    split
    · rfl
    · next more =>
      refine congrArg _ (funext fun _ => congrArg _ (funext fun nxt => ?_))
      exact ih _ (h ▸ up more) nxt (i + 1) rfl

def Walk.entry (w : Walk n len la lr α γ δ ρ) (clock : SolanaM UInt64) (input : Ptr) : SolanaM Unit :=
  main w (lookLoop w) (writeLoop w) clock input

end LeanSVM.Verify.PassedWalk

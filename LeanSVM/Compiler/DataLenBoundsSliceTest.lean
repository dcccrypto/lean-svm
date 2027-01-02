/-
  LeanSVM.Compiler.DataLenBoundsSliceTest
  The host calls that take a list of slices, hashes and address derivation, under `checkDataLenBounds`
  (`aeyakovenko/lean-svm#332`): a table is accepted when every word of it is known at the call, and refused when one is
  missing, overwritten or one byte too long.
-/
import LeanSVM.Compiler.DataLenBoundsIxTest
import LeanSVM.Compiler.DataLenBoundsSpanTest

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds.SliceTests

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.DataLenBounds
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerIRBridge
open LeanSVM.Compiler.DataLenBounds.SpanTests (spanProg accepted oneAccount)
open LeanSVM.Compiler.DataLenBounds.IxTests (emptyLayout ixInput)

/-! In `spanProg n` register 1 is a buffer of 16 bytes, 2 one of 64, 3 the data of account 0 with at least `n` bytes,
    and 4 its `data_len`. -/

/-- Pair `(pointer in ptr, len)` at byte `off` of the buffer in register 2. -/
def pair (off : Int16) (ptr : VReg) (len : Int32) : List Stmt := [.store .b8 2 off ptr, .storeImm .b8 2 (off + 8) len]

/-- `sym` over the `n` pairs at register 2, with the digest at `out + oOff`. -/
def hashBy (sym : String) (n : UInt64) (out : VReg) (oOff : Int32) : List Stmt :=
  [.constImm 11 n, .binImm .add64 12 out oOff, .syscall (some 14) sym #[2, 11, 12]]

def hash : UInt64 → VReg → Int32 → List Stmt := hashBy "sol_sha256"

def create (n : UInt64) (prog : VReg) (oOff : Int32) : List Stmt :=
  [.constImm 11 n, .binImm .add64 12 2 oOff, .syscall (some 14) "sol_create_program_address" #[2, 11, prog, 12]]

def find (n : UInt64) (prog : VReg) (oOff bump : Int32) : List Stmt :=
  [.constImm 11 n, .binImm .add64 12 2 oOff, .binImm .add64 13 2 bump,
    .syscall (some 14) "sol_try_find_program_address" #[2, 11, prog, 12, 13]]

/-! ### Accepted tables -/

/-- One pair, two pairs in either order, no pair, an empty slice behind the data, and the whole data of an account by
    its `data_len`.  The digest goes behind the table or into the account. -/
theorem hash_accepted :
    [pair 0 3 16 ++ hash 1 2 16, pair 0 3 8 ++ pair 16 1 16 ++ hash 2 2 32, pair 16 1 16 ++ pair 0 3 8 ++ hash 2 2 32,
      hash 0 2 0, .binImm .add64 6 3 32 :: pair 0 6 0 ++ hash 1 2 16,
      [.store .b8 2 0 3, .store .b8 2 8 4] ++ hash 1 2 16, pair 0 1 16 ++ hash 1 3 0].all
      (fun b => accepted (spanProg 32 b)) = true := by
  decide +kernel

theorem hash_kinds_accepted :
    ["sol_sha256", "sol_keccak256", "sol_blake3"].all
      (fun sym => accepted (spanProg 16 (pair 0 3 16 ++ hashBy sym 1 2 16)) &&
        !accepted (spanProg 15 (pair 0 3 16 ++ hashBy sym 1 2 16))) = true := by
  decide +kernel

/-- The table stays known over stores to other bytes of its buffer, stores into the account and another `alloc`. -/
theorem hash_after_other_writes :
    [[.storeImm .b8 2 16 7, .storeImm .b1 2 63 7], [.storeImm .b8 3 0 7, .storeImm .b8 0 96 7], [.alloc 6 32]].all
      (fun between => accepted (spanProg 16 (pair 0 3 16 ++ between ++ hash 1 2 16))) = true := by
  decide +kernel

theorem address_accepted :
    accepted (spanProg 32 (pair 0 3 32 ++ create 1 3 32)) = true ∧
    accepted (spanProg 32 (pair 0 3 32 ++ find 1 3 16 63)) = true := by
  decide +kernel

/-! ### Refused tables -/

/-- A slice one byte too long, a slice one byte further, a digest with room for 31 bytes. -/
theorem hash_past_end_refused :
    [pair 0 3 17 ++ hash 1 2 16, .binImm .add64 6 3 1 :: pair 0 6 16 ++ hash 1 2 16, pair 0 3 16 ++ hash 1 2 33,
      pair 0 1 17 ++ hash 1 2 16, pair 0 3 16 ++ pair 16 3 17 ++ hash 2 2 32, pair 0 3 16 ++ hash 1 3 0,
      .binImm .add64 6 3 1 :: [.store .b8 2 0 6, .store .b8 2 8 4] ++ hash 1 2 16].all
      (fun b => !accepted (spanProg 16 b)) = true := by
  decide +kernel

/-- A pair that was never stored, a pointer or a length that is missing, values read from memory, a count read from
    memory, and a table in account data, which the check does not track. -/
theorem hash_unknown_refused :
    [hash 1 2 16, pair 0 3 16 ++ hash 2 2 32, .store .b8 2 0 3 :: hash 1 2 16, .storeImm .b8 2 8 16 :: hash 1 2 16,
      .load .b8 6 3 0 :: pair 0 6 16 ++ hash 1 2 16, .load .b8 6 3 0 :: pair 0 6 0 ++ hash 1 2 16,
      [.load .b8 6 3 0, .store .b8 2 0 3, .store .b8 2 8 6] ++ hash 1 2 16,
      pair 0 3 16 ++ [.load .b8 11 3 0, .binImm .add64 12 2 16, .syscall (some 14) "sol_sha256" #[2, 11, 12]],
      [.store .b8 3 0 3, .storeImm .b8 3 8 16, .constImm 11 1, .syscall (some 14) "sol_sha256" #[3, 11, 2]]].all
      (fun b => !accepted (spanProg 16 b)) = true := by
  decide +kernel

/-- What may have overwritten the table: a part of a word, a value from memory, a store through another register or into
    the frame, a host call, also one that only reads, a CPI.  A new value in the register of the table ends it too.  The
    slice is a buffer and the digest goes into the account or, after the CPI, into the buffer, so only the table is
    missing. -/
theorem hash_overwritten_refused :
    [[.storeImm .b4 2 12 1], [.storeImm .b1 2 7 1], [.storeImm .b8 2 4 1], [.load .b8 6 3 0, .store .b8 2 8 6],
      [.binImm .add64 6 2 8, .storeImm .b8 6 0 17], [.storeImm .b8 1 0 1],
      [.constImm 6 16, .syscall none "sol_memset_" #[2, 6, 6]], [.constImm 6 8, .syscall none "sol_log_" #[3, 6]],
      [.storeStackImm .b8 (-8) 7], [.mov 2 1]].all
      (fun between => !accepted (spanProg 32 (pair 0 1 16 ++ between ++ hash 1 3 0))) = true ∧
    accepted (spanProg 32 (pair 0 1 16 ++ .syscall none "sol_invoke_signed_c" #[0, 0, 0, 0, 0] :: hash 1 2 16)) = false ∧
    accepted (spanProg 32 (.syscall none "sol_invoke_signed_c" #[0, 0, 0, 0, 0] :: pair 0 1 16 ++ hash 1 2 16)) =
      true := by
  decide +kernel

/-- A seed one byte too long, a program id with 31 bytes, an address and a bump past the buffer. -/
theorem address_past_end_refused :
    [pair 0 3 33 ++ create 1 3 32, pair 0 3 32 ++ create 1 3 33, pair 0 3 32 ++ find 1 3 33 48,
      pair 0 3 32 ++ find 1 3 16 64, pair 0 3 32 ++ find 2 3 16 48, pair 0 3 33 ++ find 1 3 16 48].all
      (fun b => !accepted (spanProg 32 b)) = true ∧
    accepted (spanProg 31 (pair 0 3 16 ++ create 1 3 32)) = false ∧
    accepted (spanProg 31 (pair 0 3 16 ++ find 1 3 16 48)) = false := by
  decide +kernel

/-! ### Branches, and the checker itself -/

/-- The length is stored on both sides of a branch, as `a` and as `b`, and the call stands behind it. -/
def branchProg (a b : Int32) : Program :=
  let p := spanProg 16 []
  { p with entry := { p.entry with blocks := #[p.entry.blocks[0]!, p.entry.blocks[1]!,
    { id := 2, stmts := #[.binImm .add64 3 0 96, .store .b8 2 0 3], term := .brCmpImm .ugt 4 99 3 #[] 4 #[] },
    { id := 3, stmts := #[.storeImm .b8 2 8 a], term := .jmp 5 #[] },
    { id := 4, stmts := #[.storeImm .b8 2 8 b], term := .jmp 5 #[] },
    { id := 5, stmts := (hash 1 2 16).toArray, term := .jmp 1 #[] }] } }

theorem branch_keeps_common_words :
    accepted (branchProg 16 16) = true ∧ accepted (branchProg 16 8) = false ∧
      accepted (branchProg 17 17) = false := by
  decide +kernel

/-- The checker itself refuses: the certificate of a good program does not pass for one whose slice is a byte longer, on
    one side of the branch or on both. -/
theorem checker_refuses_other_table :
    (inferDataLenBoundsCert (branchProg 16 16)).map (fun c =>
      (checkDataLenBounds c (branchProg 16 16), checkDataLenBounds c (branchProg 17 16),
        checkDataLenBounds c (branchProg 16 17), checkDataLenBounds c (branchProg 17 17))) =
      some (true, false, false, false) := by
  decide +kernel

/-- The statement is about the slices too: with 16 bytes of data, a table that names 17 of them does not satisfy it. -/
theorem statement_covers_slices (st : IRState) (h1 : st.vregs 1 = 1)
    (hPtr : slicePtr st.mem (st.vregs 2) 0 = 0x400000060) (hLen : sliceLen st.mem (st.vregs 2) 0 = 17) :
    ∀ sym ∈ ["sol_sha256", "sol_keccak256", "sol_blake3", "sol_create_program_address",
      "sol_try_find_program_address"], ¬ StmtAccessInBounds oneAccount st (.syscall none sym #[2, 1, 2, 2, 2]) := by
  intro sym hs h
  have hTakes := (by decide : ∀ s ∈ ["sol_sha256", "sol_keccak256", "sol_blake3", "sol_create_program_address",
    "sol_try_find_program_address"], takesSlices s = true ∧ isMemReadSyscall s = false ∧
      isStackOutSyscall s = false) sym hs
  simp only [StmtAccessInBounds, hTakes.2.1, hTakes.2.2, Bool.false_eq_true, ↓reduceIte] at h
  have h0 : callArg st #[2, 1, 2, 2, 2] 0 = st.vregs 2 := rfl
  have hCount : callArg st #[2, 1, 2, 2, 2] 1 = 1 := h1
  have hIn := h.2 hTakes.1 0 (by rw [hCount]; decide)
  rw [h0, hPtr, hLen] at hIn
  exact absurd ((accountDataAccessInBounds_iff_checkReadRegions _ _ _).mp (hIn (by decide))) (by decide)

/-! ### A run that reaches a hash -/

/-- A table with the first `n` bytes of `ix`, which begins 8 bytes behind register 2. -/
def tableStmts (n : Int32) : List Stmt :=
  [.binImm .add64 1 2 8, .alloc 4 16, .store .b8 4 0 1, .storeImm .b8 4 8 n, .constImm 5 1, .stackAddr 6 (-32)]

/-- No account and `ix_len >= 1`, then a hash of the first `n` bytes of `ix`, with the digest in the frame. -/
def ixHashProg (n : Int32) : Program where
  entry := {
    name := "ix_hash_handler"
    params := #[0]
    blocks := #[
      { id := 0, stmts := #[.load .b8 10 0 0], term := .brCmpImm .ne 10 0 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 5 1], term := .ret 5 },
      { id := 2, stmts := #[.binImm .add64 2 0 8, .load .b8 3 2 0], term := .brCmpImm .ult 3 1 1 #[] 3 #[] },
      { id := 3, stmts := (tableStmts n ++ [Stmt.syscall (some 14) "sol_sha256" #[4, 5, 6]]).toArray, term := .ret 5 }
    ]
  }
  rodata := ByteArray.empty

/-- Run statements that only touch registers and memory. -/
def runPlain : List Stmt → IRState → Option IRState
  | [], st => some st
  | s :: ss, st => if isPlainStmt s = true then (evalIRStmt s st).bind (runPlain ss) else none

theorem segs_of_runPlain {p : Program} : ∀ (ss : List Stmt) {c : IRCursor} {rest : List Stmt} {st' : IRState},
    c.stmts = ss ++ rest → runPlain ss c.st = some st' → IRSegs p c { c with stmts := rest, st := st' }
  | [], c, rest, st', hs, h => by
    obtain rfl : c.st = st' := Option.some.inj h
    obtain rfl : c.stmts = rest := hs
    exact .refl _
  | s :: ss, c, rest, st', hs, h => by
    simp only [runPlain] at h
    split at h
    · rename_i hp
      obtain ⟨st1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      exact .step (.plain (rest := ss ++ rest) hs hp h1)
        (segs_of_runPlain ss (c := { c with stmts := ss ++ rest, st := st1 }) rfl h2)
    · cases h

theorem runPlain_getD {ss : List Stmt} {st : IRState} (h : (runPlain ss st).isSome = true) :
    runPlain ss st = some ((runPlain ss st).getD st) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  simp only [hx, Option.getD_some]

def hashCert : DataLenBoundsCert := (inferDataLenBoundsCert (ixHashProg 1)).getD default

theorem ixHash1_checks : checkDataLenBounds hashCert (ixHashProg 1) = true := by
  decide +kernel

theorem ixHash2_rejected : checkDataLenBounds hashCert (ixHashProg 2) = false ∧
    inferDataLenBoundsCert (ixHashProg 2) = none := by
  decide +kernel

def hashStart : IRCursor := initCursor (ixHashProg 1) ixInput (ixHashProg 1).entry.blocks[0]!

def countState : IRState := (runPlain [.load .b8 10 0 0] hashStart.st).getD hashStart.st

def guardState : IRState := (runPlain [.binImm .add64 2 0 8, .load .b8 3 2 0] countState).getD countState

def tableState : IRState := (runPlain (tableStmts 1) guardState).getD guardState

/-- The hash is reached with a table of one slice of one byte, and `checkDataLenBounds_ix_slices` places it inside
    `ix`. -/
theorem reaches_ix_slice :
    ∃ c : IRCursor,
      c.stmts = [.syscall (some 14) "sol_sha256" #[4, 5, 6]] ∧
      IRReachWithCalls (ixHashProg 1) hashStart c ∧
      callArg c.st #[4, 5, 6] 1 = 1 ∧ sliceLen c.st.mem (callArg c.st #[4, 5, 6] 0) 0 = 1 ∧
      IxAccessInBounds emptyLayout (slicePtr c.st.mem (callArg c.st #[4, 5, 6] 0) 0)
        (sliceLen c.st.mem (callArg c.st #[4, 5, 6] 0) 0).toNat := by
  let c1 : IRCursor := { hashStart with stmts := [], st := countState }
  have hS1 : IRSegs (ixHashProg 1) hashStart c1 :=
    segs_of_runPlain [.load .b8 10 0 0] rfl (runPlain_getD (by decide +kernel))
  let c2 : IRCursor := { c1 with bid := 2, stmts := [.binImm .add64 2 0 8, .load .b8 3 2 0] }
  have hJ1 : IRStep (ixHashProg 1) c1 c2 := by
    have hCount : countState.vregs 10 = 0 := by decide +kernel
    have hTerm : evalIRTerm ((ixHashProg 1).entry.blocks[0]!).term c1.st = .jump 2 #[] := by
      change evalIRTerm (.brCmpImm .ne 10 0 1 #[] 2 #[]) countState = .jump 2 #[]
      simp only [evalIRTerm, hCount]
      exact ite_eq_right (by decide)
    have hB0 : findBlock? c1.func.blocks.toList 0 = some (ixHashProg 1).entry.blocks[0]! := rfl
    have hB2 : findBlock? c1.func.blocks.toList 2 = some (ixHashProg 1).entry.blocks[2]! := rfl
    exact .jump rfl hB0 hTerm hB2 rfl
  let c3 : IRCursor := { c2 with stmts := [], st := guardState }
  have hS2 : IRSegs (ixHashProg 1) c2 c3 :=
    segs_of_runPlain [.binImm .add64 2 0 8, .load .b8 3 2 0] rfl (runPlain_getD (by decide +kernel))
  let c4 : IRCursor := { c3 with
    bid := 3, stmts := tableStmts 1 ++ [.syscall (some 14) "sol_sha256" #[4, 5, 6]] }
  have hJ2 : IRStep (ixHashProg 1) c3 c4 := by
    have hIxLen : guardState.vregs 3 = 1 := by decide +kernel
    have hTerm : evalIRTerm ((ixHashProg 1).entry.blocks[2]!).term c3.st = .jump 3 #[] := by
      change evalIRTerm (.brCmpImm .ult 3 1 1 #[] 3 #[]) guardState = .jump 3 #[]
      simp only [evalIRTerm, hIxLen]
      exact ite_eq_right (by decide)
    have hB2 : findBlock? c3.func.blocks.toList 2 = some (ixHashProg 1).entry.blocks[2]! := rfl
    have hB3 : findBlock? c3.func.blocks.toList 3 = some (ixHashProg 1).entry.blocks[3]! := rfl
    exact .jump rfl hB2 hTerm hB3 rfl
  let c5 : IRCursor := { c4 with stmts := [.syscall (some 14) "sol_sha256" #[4, 5, 6]], st := tableState }
  have hS3 : IRSegs (ixHashProg 1) c4 c5 :=
    segs_of_runPlain (tableStmts 1) rfl (runPlain_getD (by decide +kernel))
  have hReach : IRReachWithCalls (ixHashProg 1) hashStart c5 :=
    irReachWithCalls_of_irSegs (hS1.trans (.step hJ1 (hS2.trans (.step hJ2 hS3))))
  have hValid : ValidDataLenEntryState hashCert emptyLayout (ixHashProg 1) ixInput :=
    { hMinSlots := by decide +kernel
      hHeaders := fun _ h => by cases h
      hIxHeaders := ⟨by decide, by decide⟩
      hInputPtr := rfl
      hRodata := rfl
      hStackLo := by decide
      hStackHi := by decide
      hStdAbi := by decide +kernel }
  have hCpi : CpiHostBounded emptyLayout ixInput.hostState := fun _ _ _ _ _ _ _ _ _ _ h => by cases h
  have hCount : callArg tableState #[4, 5, 6] 1 = 1 := by decide +kernel
  have hPtr : slicePtr tableState.mem (callArg tableState #[4, 5, 6] 0) 0 = emptyLayout.ixBase := by decide +kernel
  have hLen : sliceLen tableState.mem (callArg tableState #[4, 5, 6] 0) 0 = 1 := by decide +kernel
  have h : SliceIxInBounds emptyLayout tableState #[4, 5, 6] 0 :=
    checkDataLenBounds_ix_slices ixHash1_checks hValid hCpi (by rfl) hReach rfl rfl
      (show 0 < (callArg tableState #[4, 5, 6] 1).toNat by rw [hCount]; decide)
      (show 0 < (sliceLen tableState.mem (callArg tableState #[4, 5, 6] 0) 0).toNat by rw [hLen]; decide)
  refine ⟨c5, rfl, hReach, hCount, hLen, ?_⟩
  change IxAccessInBounds emptyLayout (slicePtr tableState.mem (callArg tableState #[4, 5, 6] 0) 0)
    (sliceLen tableState.mem (callArg tableState #[4, 5, 6] 0) 0).toNat
  simp only [SliceIxInBounds, hPtr, hLen] at h ⊢
  rcases h with hBelow | hIn | hProg
  · exact absurd hBelow (by decide)
  · exact hIn
  · exact absurd hProg.1 (by decide)

end LeanSVM.Compiler.DataLenBounds.SliceTests

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.DataLenBounds.SliceTests"

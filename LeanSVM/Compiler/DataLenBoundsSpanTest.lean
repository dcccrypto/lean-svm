/-
  LeanSVM.Compiler.DataLenBoundsSpanTest
  The host calls of `syscallSpans` under `checkDataLenBounds` (`aeyakovenko/lean-svm#332`): each span is accepted up to
  its last byte and refused one byte further.  Two limits are coarser: 64 KiB from a constant in
  `.rodata`, and 1024 bytes from a frame address.
-/
import LeanSVM.Compiler.DataLenBoundsInfer
import LeanSVM.Compiler.DataLenBoundsSound
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds.SpanTests

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.DataLenBounds
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerProofs

/-- Takes a buffer of 16 bytes (`v1`, it ends at the count of `alloc`) and one of 64 (`v2`), checks that account 0 has
    `len` bytes of data (`v3`) and at least one account (`v0` is the input), and runs `body`. -/
def spanProg (len : Int32) (body : List Stmt) : Program where
  entry := {
    name := "span_handler"
    params := #[0]
    blocks := #[
      { id := 0, stmts := #[.alloc 1 16, .alloc 2 64, .load .b8 4 0 88], term := .brCmpImm .ult 4 len 1 #[] 2 #[] },
      { id := 1, stmts := #[.constImm 5 1], term := .ret 5 },
      { id := 2, stmts := (Stmt.binImm .add64 3 0 96 :: body ++ [Stmt.constImm 5 0]).toArray, term := .ret 5 }
    ]
  }
  rodata := ⟨#[1, 2, 3, 4, 5, 6, 7, 8]⟩

def accepted (p : Program) : Bool := (inferDataLenBoundsCert p).isSome

/-! The calls, each pointer as `register + offset`. -/

def copy (dst : VReg) (dOff : Int32) (src : VReg) (sOff : Int32) (n : UInt64) : List Stmt :=
  [.binImm .add64 10 dst dOff, .binImm .add64 11 src sOff, .constImm 12 n, .syscall none "sol_memcpy_" #[10, 11, 12]]

def fill (dst : VReg) (dOff : Int32) (n : UInt64) : List Stmt :=
  [.binImm .add64 10 dst dOff, .constImm 11 0, .constImm 12 n, .syscall none "sol_memset_" #[10, 11, 12]]

def compare (a : VReg) (aOff : Int32) (b : VReg) (bOff : Int32) (n : UInt64) (out : VReg) (oOff : Int32) : List Stmt :=
  [.binImm .add64 10 a aOff, .binImm .add64 11 b bOff, .constImm 12 n, .binImm .add64 13 out oOff,
    .syscall none "sol_memcmp_" #[10, 11, 12, 13]]

def returned (out : VReg) (oOff : Int32) (n : UInt64) (id : VReg) (iOff : Int32) : List Stmt :=
  [.binImm .add64 10 out oOff, .constImm 11 n, .binImm .add64 12 id iOff,
    .syscall (some 14) "sol_get_return_data" #[10, 11, 12]]

def recover (hash : VReg) (hOff : Int32) (sig : VReg) (sOff : Int32) (out : VReg) (oOff : Int32) : List Stmt :=
  [.binImm .add64 10 hash hOff, .constImm 11 0, .binImm .add64 12 sig sOff, .binImm .add64 13 out oOff,
    .syscall (some 14) "sol_secp256k1_recover" #[10, 11, 12, 13]]

/-! ### `sol_memcpy_` -/

/-- Within account data, from data into a buffer, from a buffer into data, from `.rodata`; each to the last byte. -/
theorem copy_accepted :
    [copy 3 8 3 0 8, copy 1 0 3 0 16, copy 3 0 1 0 16, copy 1 8 2 56 8,
      [.constRodata 6 0, .constImm 12 8, .syscall none "sol_memcpy_" #[1, 6, 12]]].all
      (fun b => accepted (spanProg 16 b)) = true := by
  decide +kernel

/-- One byte too long or too far, at the destination and at the source.  The third runs over the count of `alloc`, which
    follows the buffer `v1`. -/
theorem copy_past_end_refused :
    [copy 3 8 3 0 9, copy 2 0 3 1 16, copy 1 0 2 0 17, copy 3 0 2 0 17, copy 1 9 2 0 8, copy 2 0 1 0 17].all
      (fun b => !accepted (spanProg 16 b)) = true := by
  decide +kernel

/-- A copy may be as long as the guarded data, also above 1024 bytes. -/
theorem copy_long :
    accepted (spanProg 4096 (copy 3 2048 3 0 2048)) = true ∧
    accepted (spanProg 4096 (copy 3 2048 3 0 2049)) = false ∧
    accepted (spanProg 4095 (copy 3 2048 3 0 2048)) = false := by
  decide +kernel

/-- The limit for `.rodata` is 64 KiB from the constant, not the size of the table. -/
theorem copy_rodata_limit :
    let fromTable (n : UInt64) : List Stmt := [.constRodata 6 0, .constImm 12 n, .syscall none "sol_memcpy_" #[3, 6, 12]]
    accepted (spanProg 65537 (fromTable 65536)) = true ∧
    accepted (spanProg 65537 (fromTable 65537)) = false ∧
    accepted (spanProg 65537 (fill 3 0 65537)) = true := by
  decide +kernel

/-- A length read at run time has no bound, and neither has a pointer read from memory. -/
theorem copy_unknown_refused :
    [[.load .b8 12 3 0, .syscall none "sol_memcpy_" #[1, 3, 12]],
      [.load .b8 6 3 0, .constImm 12 8, .syscall none "sol_memcpy_" #[1, 6, 12]],
      [.load .b8 6 3 0, .constImm 12 8, .syscall none "sol_memcpy_" #[6, 3, 12]],
      [.syscall none "sol_memcpy_" #[1, 3]]].all
      (fun b => !accepted (spanProg 16 b)) = true := by
  decide +kernel

/-- A length that is compared with a constant before the call is refused too: the check keeps no upper bound. -/
theorem copy_compared_length_refused :
    let p := spanProg 16 []
    accepted { p with entry := { p.entry with blocks := #[p.entry.blocks[0]!, p.entry.blocks[1]!,
      { id := 2, stmts := #[.binImm .add64 3 0 96, .load .b8 12 3 0], term := .brCmpImm .ugt 12 16 1 #[] 3 #[] },
      { id := 3, stmts := #[.syscall none "sol_memcpy_" #[1, 3, 12]], term := .jmp 1 #[] }] } } = false := by
  decide +kernel

/-! ### `sol_memset_` -/

theorem fill_accepted :
    [fill 1 0 16, fill 2 8 56, fill 3 0 16, fill 3 15 1].all (fun b => accepted (spanProg 16 b)) = true := by
  decide +kernel

theorem fill_past_end_refused :
    [fill 1 0 17, fill 1 1 16, fill 2 8 57, fill 3 0 17, fill 3 15 2].all
      (fun b => !accepted (spanProg 16 b)) = true := by
  decide +kernel

/-- The flags, the key, the owner and the lamports of an account can be written by one call, as stores can write them. -/
theorem fill_header_accepted : accepted (spanProg 16 (fill 3 (-87) 79)) = true := by decide +kernel

/-- No write over `data_len`, over the marker of the account, over the account count or into `.rodata`. -/
theorem fill_header_refused :
    [fill 3 (-8) 8, fill 3 (-9) 2, fill 3 (-1) 1, fill 3 (-88) 1,
      [.constImm 12 8, .syscall none "sol_memset_" #[0, 12, 12]],
      [.constRodata 6 0, .constImm 12 1, .syscall none "sol_memset_" #[6, 12, 12]]].all
      (fun b => !accepted (spanProg 16 b)) = true := by
  decide +kernel

/-- A buffer taken after a CPI has no known place. -/
theorem fill_after_cpi :
    let call : Stmt := .syscall none "sol_invoke_signed_c" #[0, 0, 0, 0, 0]
    accepted (spanProg 16 (call :: fill 1 0 16)) = true ∧
    accepted (spanProg 16 (call :: .alloc 6 16 :: fill 6 0 16)) = false ∧
    accepted (spanProg 16 (call :: fill 3 0 16)) = false := by
  decide +kernel

/-! ### `sol_memcmp_` -/

theorem compare_accepted :
    [compare 3 0 3 8 8 1 0, compare 3 0 2 0 16 1 12, compare 2 48 3 0 16 3 12,
      [.constRodata 6 0, .constImm 12 8, .syscall none "sol_memcmp_" #[6, 3, 12, 1]],
      [.constRodata 6 0, .constImm 12 8, .syscall none "sol_memcmp_" #[3, 6, 12, 1]]].all
      (fun b => accepted (spanProg 16 b)) = true := by
  decide +kernel

/-- Either side one byte too long, and a result of four bytes with room for three. -/
theorem compare_past_end_refused :
    [compare 3 0 2 0 17 1 0, compare 2 0 3 0 17 1 0, compare 3 9 2 0 8 1 0, compare 2 0 3 9 8 1 0,
      compare 3 0 3 8 8 1 13, compare 3 0 3 8 8 3 13].all
      (fun b => !accepted (spanProg 16 b)) = true := by
  decide +kernel

/-! ### `sol_get_return_data` -/

/-- With length zero the call asks for the size only, and touches no memory. -/
theorem returned_accepted :
    [returned 1 0 16 2 0, returned 1 0 16 2 32, returned 2 0 32 2 32,
      [.constImm 10 0, .syscall (some 14) "sol_get_return_data" #[10, 10, 10]]].all
      (fun b => accepted (spanProg 16 b)) = true := by
  decide +kernel

/-- One byte too many of data, and a program id of 32 bytes with room for 31. -/
theorem returned_past_end_refused :
    [returned 1 0 17 2 0, returned 1 0 16 2 33, returned 2 0 1 1 0, returned 3 0 17 2 0,
      [.constImm 10 0, .constImm 11 1, .syscall (some 14) "sol_get_return_data" #[10, 11, 10]]].all
      (fun b => !accepted (spanProg 16 b)) = true := by
  decide +kernel

/-! ### `sol_secp256k1_recover` -/

theorem recover_accepted :
    accepted (spanProg 160 (recover 3 0 3 32 3 96)) = true ∧
    [recover 3 0 3 32 2 0, recover 3 64 2 0 2 0, recover 2 32 2 0 2 0, recover 2 0 2 0 3 32,
      [.constRodata 6 0, .constImm 11 0, .syscall (some 14) "sol_secp256k1_recover" #[6, 11, 6, 2]]].all
      (fun b => accepted (spanProg 96 b)) = true := by
  decide +kernel

/-- The hash, the signature and the key, each with room for one byte less. -/
theorem recover_past_end_refused :
    [recover 3 65 2 0 2 0, recover 2 0 3 33 2 0, recover 2 0 2 0 3 33, recover 2 33 2 0 2 0, recover 2 0 2 1 2 0,
      recover 2 0 2 0 2 1].all
      (fun b => !accepted (spanProg 96 b)) = true := by
  decide +kernel

/-! ### The checker and the statement -/

/-- The checker itself refuses: the certificate of the good program does not pass for one that copies a byte more. -/
theorem checker_refuses_longer_copy :
    (inferDataLenBoundsCert (spanProg 16 (copy 1 0 3 0 16))).map (fun c =>
      (checkDataLenBounds c (spanProg 16 (copy 1 0 3 0 16)), checkDataLenBounds c (spanProg 16 (copy 1 0 3 0 17)),
        checkDataLenBounds c (spanProg 15 (copy 1 0 3 0 16)))) = some (true, false, false) := by
  decide +kernel

/-- Calls that take a list of slices, and calls nobody knows, have no row and stay refused. -/
theorem slices_refused :
    ["sol_sha256", "sol_keccak256", "sol_blake3", "sol_create_program_address", "sol_try_find_program_address",
      "sol_memmove_", "sol_unknown"].all
      (fun sym => (syscallSpans sym).isEmpty && !accepted (spanProg 16 [.syscall (some 14) sym #[1, 2, 2, 2, 2]])) =
        true := by
  decide +kernel

/-- One account with 16 bytes of data and the 10 KiB it may grow by. -/
def oneAccount : List (Ptr × AccountRegion) :=
  [(0x400000060, { mapped := 16, reserved := 10256, writable := true, delta := 0 })]

/-- The statement is about the new calls too: with 16 bytes of data, a copy of 17 bytes out of them does not satisfy it,
    nor does one into them, and nor does a result of `sol_memcmp_` at byte 13. -/
theorem statement_covers_spans (st : IRState) (h1 : st.vregs 1 = 0x400000060) (h3 : st.vregs 3 = 17)
    (h4 : st.vregs 4 = 0x40000006d) :
    ∀ s ∈ [Stmt.syscall none "sol_memcpy_" #[2, 1, 3], .syscall none "sol_memcpy_" #[1, 2, 3],
      .syscall none "sol_memset_" #[1, 2, 3], .syscall none "sol_memcmp_" #[2, 2, 3, 4],
      .syscall none "sol_get_return_data" #[1, 3, 2], .syscall none "sol_secp256k1_recover" #[1, 3, 2, 2],
      .syscall none "sol_secp256k1_recover" #[2, 3, 1, 2], .syscall none "sol_secp256k1_recover" #[2, 3, 2, 1]],
      ¬ StmtAccessInBounds oneAccount st s := by
  intro s hs h
  have use : ∀ (sym : String) (args : Array VReg) (sp : Span) (addr : Ptr) (w : Nat),
      s = .syscall none sym args → isMemReadSyscall sym = false → isStackOutSyscall sym = false →
      sp ∈ syscallSpans sym → callArg st args sp.ptr = addr → sp.len.width (callArg st args) = w → 0 < w →
      Simd0460.StrictState.checkReadRegions oneAccount addr w = true := by
    intro sym args sp addr w hEq hR hO hSp hAddr hW hPos
    subst hEq
    simp only [StmtAccessInBounds, hR, hO, Bool.false_eq_true, ↓reduceIte] at h
    have := h sp hSp (by omega)
    rw [hAddr, hW] at this
    exact (accountDataAccessInBounds_iff_checkReadRegions _ _ _).mp this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with hs | hs | hs | hs | hs | hs | hs | hs
  · exact absurd (use _ _ ⟨false, 1, .arg 2⟩ _ 17 hs rfl rfl (by simp [syscallSpans]) h1 (congrArg UInt64.toNat h3)
      (by decide)) (by decide)
  · exact absurd (use _ _ ⟨true, 0, .arg 2⟩ _ 17 hs rfl rfl (by simp [syscallSpans]) h1 (congrArg UInt64.toNat h3)
      (by decide)) (by decide)
  · exact absurd (use _ _ ⟨true, 0, .arg 2⟩ _ 17 hs rfl rfl (by simp [syscallSpans]) h1 (congrArg UInt64.toNat h3)
      (by decide)) (by decide)
  · exact absurd (use _ _ ⟨true, 3, .bytes 4⟩ _ 4 hs rfl rfl (by simp [syscallSpans]) h4 rfl (by decide)) (by decide)
  · exact absurd (use _ _ ⟨true, 0, .arg 1⟩ _ 17 hs rfl rfl (by simp [syscallSpans]) h1 (congrArg UInt64.toNat h3)
      (by decide)) (by decide)
  · exact absurd (use _ _ ⟨false, 0, .bytes 32⟩ _ 32 hs rfl rfl (by simp [syscallSpans]) h1 rfl
      (by decide)) (by decide)
  · exact absurd (use _ _ ⟨false, 2, .bytes 64⟩ _ 64 hs rfl rfl (by simp [syscallSpans]) h1 rfl
      (by decide)) (by decide)
  · exact absurd (use _ _ ⟨true, 3, .bytes 64⟩ _ 64 hs rfl rfl (by simp [syscallSpans]) h1 rfl
      (by decide)) (by decide)

end LeanSVM.Compiler.DataLenBounds.SpanTests

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.DataLenBounds.SpanTests"

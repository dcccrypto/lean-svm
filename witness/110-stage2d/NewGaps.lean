import LeanSVM.Compiler.StrictElfDischarge
import LeanSVM.Compiler.StrictElfDischargeCursor
/-! Probes of lean-svm 1efcae0 (Stage 2D Slice 1).  Reuses Toly's own sibling-overlap certificates
    (`syscallInit*`, `calleeInit*`, SpillReachability.lean) and varies ONE thing at a time.
    true = checker accepts, false = rejects.  All by `decide +kernel`. -/
set_option autoImplicit false
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.SpillReachability LeanSVM.Compiler.SpillTransfer
open LeanSVM.Compiler.RuntimeFrameSafety LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramBlockRefinement

namespace NewGaps

def helperOf (stmts : Array Stmt) : Func :=
  { syscallInitHelperA with nextVReg := 30, blocks := #[{ id := 0, stmts := stmts, term := .ret 14 }] }

def sysChk (stmts : Array Stmt) : Bool :=
  checkSpillProgFrame syscallInitFrameCert syscallInitEntryCert syscallInitHelperCerts
    ((STACK_MEM_LO + 4096).toNat : Int) syscallInitSpillCert
    { syscallInitProg with helpers := #[helperOf stmts, siblingSpillB] }

theorem s0_control : sysChk #[.stackAddr 10 (-8), .constImm 11 0, .constImm 12 8,
    .syscall (some 13) "sol_memset_" #[10, 11, 12], .loadStack .b8 14 (-8)] = true := by decide +kernel

/-- no initialisation at all -> rejected (sanity: probe harness can return false) -/
theorem s00_noinit : sysChk #[.stackAddr 10 (-8), .loadStack .b8 14 (-8)] = false := by decide +kernel

/-- PARTIAL LENGTH: memset 4 bytes, read 8 -> must be rejected -/
theorem s1_partial_len : sysChk #[.stackAddr 10 (-8), .constImm 11 0, .constImm 12 4,
    .syscall (some 13) "sol_memset_" #[10, 11, 12], .loadStack .b8 14 (-8)] = false := by decide +kernel

/-- partial, read only the initialised 4 bytes -> accepted -/
theorem s2_partial_read_covered : sysChk #[.stackAddr 10 (-8), .constImm 11 0, .constImm 12 4,
    .syscall (some 13) "sol_memset_" #[10, 11, 12], .loadStack .b4 14 (-8)] = true := by decide +kernel

/-- NON-CONSTANT length -> no span, rejected (coverage gap, sound) -/
theorem s3_nonconst_len : sysChk #[.stackAddr 10 (-8), .constImm 11 0,
    .syscall (some 12) "sol_log_compute_units_" #[],
    .syscall (some 13) "sol_memset_" #[10, 11, 12], .loadStack .b8 14 (-8)] = false := by decide +kernel

/-- sol_get_return_data into buffer: no span -> rejected -/
theorem s4_get_return_data : sysChk #[.stackAddr 10 (-8), .constImm 12 8,
    .syscall (some 13) "sol_get_return_data" #[10, 12, 11], .loadStack .b8 14 (-8)] = false := by decide +kernel

/-- sol_secp256k1_recover output -> rejected -/
theorem s5_secp : sysChk #[.stackAddr 10 (-8), .constImm 11 0, .constImm 12 0, .constImm 15 0,
    .syscall (some 13) "sol_secp256k1_recover" #[11, 12, 15, 10], .loadStack .b8 14 (-8)] = false := by decide +kernel

/-- sol_memcpy_ const length 8 -> accepted -/
theorem s6_memcpy : sysChk #[.stackAddr 10 (-8), .constImm 11 0, .constImm 12 8,
    .syscall (some 13) "sol_memcpy_" #[10, 11, 12], .loadStack .b8 14 (-8)] = true := by decide +kernel

end NewGaps

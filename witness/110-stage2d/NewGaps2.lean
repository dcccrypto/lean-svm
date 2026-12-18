import LeanSVM.Compiler.StrictElfDischarge
import LeanSVM.Compiler.StrictElfDischargeCursor
set_option autoImplicit false
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.SpillReachability LeanSVM.Compiler.SpillTransfer
open LeanSVM.Compiler.RuntimeFrameSafety LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramBlockRefinement
/-! callee-initialised buffer probes (calleeWrites), reusing `calleeInit*` certs of SpillReachability.lean -/
namespace NewGaps2

def chk (callee : Func) (callerStmts : Array Stmt) (cert : SpillProgCert := calleeInitSpillCert) : Bool :=
  checkSpillProgFrame calleeInitFrameCert calleeInitEntryCert calleeInitHelperCerts
    ((STACK_MEM_LO + 4096).toNat : Int) cert
    { calleeInitProg with helpers := #[callee, { calleeInitHelperA with
        blocks := #[{ id := 0, stmts := callerStmts, term := .ret 12 }] }, siblingSpillB] }

def callerStd : Array Stmt := #[.stackAddr 10 (-8), .call (some 11) "writePtr" #[10], .loadStack .b8 12 (-8)]

theorem c0_control : chk writePtrCallee callerStd = true := by decide +kernel

/-- callee stores only 4 bytes but the certificate claims 8 -> rejected -/
theorem c1_callee_writes_less : chk { writePtrCallee with
    blocks := #[{ id := 0, stmts := #[.constImm 21 7, .store .b4 20 0 21], term := .ret 21 }] } callerStd = false := by
  decide +kernel

/-- callee stores 8 bytes at pointer+4 (wrong bytes) -> rejected -/
theorem c2_callee_wrong_offset : chk { writePtrCallee with
    blocks := #[{ id := 0, stmts := #[.constImm 21 7, .store .b8 20 4 21], term := .ret 21 }] } callerStd = false := by
  decide +kernel

/-- callee stores nothing but certificate claims -> rejected -/
theorem c3_callee_no_store : chk { writePtrCallee with
    blocks := #[{ id := 0, stmts := #[.constImm 21 7], term := .ret 21 }] } callerStd = false := by
  decide +kernel

/-- caller reads 8 bytes at -16 (callee wrote only [-8,0)) -> rejected -/
theorem c4_read_outside : chk writePtrCallee
    #[.stackAddr 10 (-8), .call (some 11) "writePtr" #[10], .loadStack .b8 12 (-16)] = false := by decide +kernel

/-- callee given a pointer ONE slot lower (-16): bytes [-16,-8) written, read at -8 -> rejected -/
theorem c5_ptr_shift : chk writePtrCallee
    #[.stackAddr 10 (-16), .call (some 11) "writePtr" #[10], .loadStack .b8 12 (-8)] = false := by decide +kernel

/-- callee call with NON-pointer arg (constant) then read of the slot -> rejected -/
theorem c6_nonptr_arg : chk writePtrCallee
    #[.stackAddr 10 (-8), .constImm 9 0, .call (some 11) "writePtr" #[9], .loadStack .b8 12 (-8)] = false := by decide +kernel

end NewGaps2

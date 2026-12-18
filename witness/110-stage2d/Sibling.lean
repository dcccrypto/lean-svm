import LeanSVM.Compiler.StrictElfDischarge
import LeanSVM.Compiler.StrictElfDischargeCursor
/-! Residual of row 4 at lean-svm HEAD: a read-back of an own-frame buffer that was initialised by a SYSCALL
    (or a callee) is not tracked as written, so it must be disjoint from every reachable function's spill range,
    including a sibling's. Same certificates as Toly's `negative_uncertified_rejected` (SpillReachability.lean:2366). -/
set_option autoImplicit false
open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.SpillReachability LeanSVM.Compiler.SpillTransfer
open LeanSVM.Compiler.RuntimeFrameSafety LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramBlockRefinement

def helpersWith (stmts : Array Stmt) : Program :=
  { multiDepthProg with
    helpers := #[multiDepthHelperH, multiDepthHelperB,
      { multiDepthHelperA with blocks := #[{ id := 0, stmts := stmts, term := .ret 11 }] }] }

/-- control: buffer initialised by an OWN store, then read back: accepted (as in `multiDepth_access_and_frame`) -/
theorem ownStore_readback_accepted :
    checkSpillProgFrame multiDepthFrameCert multiDepthEntryCert multiDepthHelperCerts
      ((STACK_MEM_LO + 4096).toNat : Int) multiDepthSpillCert
      (helpersWith #[.storeStackImm .b8 (-8) 77, .loadStack .b8 11 (-8)]) = true := by decide

/-- same read-back, but the buffer is initialised by a syscall (memset of the slot): ACCEPTED at 1efcae0 (was rejected at f25df95) -/
theorem syscallInit_readback_now_accepted :
    checkSpillProgFrame multiDepthFrameCert multiDepthEntryCert multiDepthHelperCerts
      ((STACK_MEM_LO + 4096).toNat : Int) multiDepthSpillCert
      (helpersWith #[.stackAddr 1 (-8), .constImm 2 0, .constImm 3 8,
        .syscall none "sol_memset_" #[1, 2, 3], .loadStack .b8 11 (-8)]) = true := by decide

#print axioms ownStore_readback_accepted
#print axioms syscallInit_readback_now_accepted

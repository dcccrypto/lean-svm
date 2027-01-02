/-
  Examples.SyscallReadBounds
  Kernel-checked read-bounds VC on compiled programs that copy, fill and compare memory, ask for return data or recover
  a signer by a host call (`aeyakovenko/lean-svm#332`).

  `keyGate` copies a key from the instruction data into a stack buffer, compares it with the one in the account and
  writes the answer.  The `...Short` variants differ in one guard, by one byte, and are refused.  (The compiler itself
  refuses a call that leaves its `stackAlloc` buffer; `DataLenBoundsSpanTest` has that case for the check.)  The programs
  of `Examples.CertifySyscalls` are pinned too.
-/
import Examples.CertifySyscalls
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Compiler.LowerTraceToExpr
import LeanSVM.Svm.ChainExt

set_option autoImplicit false

namespace Examples.SyscallReadBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.DataLenBounds LeanSVM.Svm

/-- Compare the key in the instruction data with the first 32 bytes of account 0 and write the answer behind them. -/
@[inline] def keyGateWith (dataLen ixLen : UInt64) (input : Ptr) : SolanaM Unit := do
  let (acc, ix, _) ← Input.parse1 input
  SolanaM.require ((← AccountView.dataLen acc) ≥ dataLen) Err.invalidAccountData
  SolanaM.require (ix.len ≥ ixLen) Err.invalidInstructionData
  let key ← stackAlloc 32
  memcpy key ix.ptr 32
  let res ← stackAlloc 8
  memset res 0 8
  sysMemcmp key (AccountView.dataPtr acc) 32 res
  storeU64 (AccountView.dataPtr acc) 32 (← loadU64 res 0)

def keyGate (input : Ptr) : SolanaM Unit := keyGateWith 40 32 input
def keyGateDataShort (input : Ptr) : SolanaM Unit := keyGateWith 39 32 input
def keyGateIxShort (input : Ptr) : SolanaM Unit := keyGateWith 40 31 input

/-- Two accounts: the first 2048 bytes of account 0 go to account 1. -/
@[inline] def copyAccountWith (srcLen dstLen : UInt64) (input : Ptr) : SolanaM Unit := do
  let (a0, a1, _, _) ← Input.parse2 input
  SolanaM.require ((← AccountView.dataLen a0) ≥ srcLen) Err.invalidAccountData
  SolanaM.require ((← AccountView.dataLen a1) ≥ dstLen) Err.invalidAccountData
  memcpy (AccountView.dataPtr a1) (AccountView.dataPtr a0) 2048

def copyAccount (input : Ptr) : SolanaM Unit := copyAccountWith 2048 2048 input
def copyAccountSrcShort (input : Ptr) : SolanaM Unit := copyAccountWith 2047 2048 input
def copyAccountDstShort (input : Ptr) : SolanaM Unit := copyAccountWith 2048 2047 input

/-- Ask for the size of the return data, then for the data and the program it is from. -/
def returned (input : Ptr) : SolanaM Unit := do
  let (acc, _, _) ← Input.parse1 input
  SolanaM.require ((← AccountView.dataLen acc) ≥ 16) Err.invalidAccountData
  let size ← getReturnData 0 0 0
  storeU64 (AccountView.dataPtr acc) 0 size
  let id ← stackAlloc 32
  let buf ← stackAlloc 16
  let _ ← getReturnData buf 16 id
  storeU64 (AccountView.dataPtr acc) 8 (← loadU64 buf 0)

/-- Recover a key from a hash and a signature in the instruction data into account 0. -/
@[inline] def recoverWith (ixLen dataLen : UInt64) (input : Ptr) : SolanaM Unit := do
  let (acc, ix, _) ← Input.parse1 input
  SolanaM.require ((← AccountView.dataLen acc) ≥ dataLen) Err.invalidAccountData
  SolanaM.require (ix.len ≥ ixLen) Err.invalidInstructionData
  let _ ← secp256k1Recover ix.ptr 0 (ix.ptr + 32) (AccountView.dataPtr acc)

def recover (input : Ptr) : SolanaM Unit := recoverWith 96 64 input
def recoverIxShort (input : Ptr) : SolanaM Unit := recoverWith 95 64 input
def recoverDataShort (input : Ptr) : SolanaM Unit := recoverWith 96 63 input

open Lean Elab Command in
run_cmd do
  for (src, dst) in [(``keyGate, `keyGateProg), (``keyGateDataShort, `keyGateDataShortProg),
      (``keyGateIxShort, `keyGateIxShortProg), (``copyAccount, `copyAccountProg),
      (``copyAccountSrcShort, `copyAccountSrcShortProg), (``copyAccountDstShort, `copyAccountDstShortProg),
      (``returned, `returnedProg), (``recover, `recoverProg), (``recoverIxShort, `recoverIxShortProg),
      (``recoverDataShort, `recoverDataShortProg), (``Examples.CertifySyscalls.copy, `copyProg),
      (``Examples.CertifySyscalls.compare, `compareProg), (``Examples.CertifySyscalls.units, `unitsProg)] do
    match diagnoseStrict (← getEnv) src {} with
    | .error err => throwError "compiling {src} failed: {repr err}"
    | .ok res =>
      liftTermElabM <| addDecl <| .defnDecl
        { name := `Examples.SyscallReadBounds ++ dst
          levelParams := []
          type := mkConst ``LeanSVM.Compiler.Program
          value := toExpr res.optProg
          hints := .abbrev
          safety := .safe }

/-- `(minSlots, entry rank, ix parameter)` of a certificate. -/
def shape (c : DataLenBoundsCert) : Nat × Nat × Bool := (c.minSlots, c.entry.rank, usesIxParam c)

theorem keyGate_certified : (certifyReadBounds keyGateProg).map shape = some (1, 0, false) := by decide +kernel

theorem copyAccount_certified : (certifyReadBounds copyAccountProg).map shape = some (2, 0, false) := by
  decide +kernel

theorem returned_certified : (certifyReadBounds returnedProg).map shape = some (1, 0, false) := by decide +kernel

theorem recover_certified : (certifyReadBounds recoverProg).map shape = some (1, 0, false) := by decide +kernel

theorem certifySyscalls_certified :
    [copyProg, compareProg, unitsProg].all (fun p => (certifyReadBounds p).isSome) = true := by
  decide +kernel

/-- One byte less of account data or of instruction data. -/
theorem short_refused :
    [keyGateDataShortProg, keyGateIxShortProg, copyAccountSrcShortProg, copyAccountDstShortProg, recoverIxShortProg,
      recoverDataShortProg].all (fun p => (certifyReadBounds p).isNone) = true := by
  decide +kernel

/-- Every memory access of the compiled `keyGate`, those of its three host calls included, stays within live account data
    on every transaction without duplicates that has at least one account.  For the instruction data see
    `checkDataLenBounds_ix_spans`. -/
theorem keyGate_read_bounds_safe (rodataBytes : ByteArray) (rodataBase : UInt64)
    (cpiTcb : VerifyCpiHandler → Prop) (cert : DataLenBoundsCert)
    (h : certifyReadBounds keyGateProg = some cert) :
    ReadBoundsSafe rodataBytes rodataBase cpiTcb cert keyGateProg := by
  have hShape := keyGate_certified
  rw [h] at hShape
  simp only [shape, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hShape
  exact readBoundsSafe_of_check (certifyReadBounds_checks h) (by omega) hShape.2.2

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.SyscallReadBounds."

end Examples.SyscallReadBounds

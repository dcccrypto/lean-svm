/-
  Examples.SliceReadBounds
  Kernel-checked read-bounds VC on compiled programs that hash or derive an address (`aeyakovenko/lean-svm#332`).

  `Examples.HashCheck` hashes its whole instruction data and is pinned as it is.  `vault` derives an address from a
  constant and a key in the instruction data, and writes it to the account.  The other variants differ in one guard,
  one length or the start of the slice, and are refused; `vaultDataShort` at the copy of the address.
-/
import Examples.HashCheck
import LeanSVM.Compiler.CertifyDriver
import LeanSVM.Compiler.LowerTraceToExpr
import LeanSVM.Svm.ChainExt

set_option autoImplicit false

namespace Examples.SliceReadBounds

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.Proofs
open LeanSVM.Compiler.DataLenBounds LeanSVM.Svm

/-- Hash the whole instruction data, or as many bytes as it has from `skip` on, into account 0. -/
@[inline] def hashWith (dataLen skip : UInt64) (input : Ptr) : SolanaM Unit := do
  let (acc, ix, _) ← Input.parse1 input
  SolanaM.require ((← AccountView.dataLen acc) ≥ dataLen) Err.invalidAccountData
  let desc ← stackAlloc 16
  storeU64 desc 0 (ix.ptr + skip)
  storeU64 desc 8 ix.len
  let _ ← sha256 desc 1 (AccountView.dataPtr acc)

def hashAll (input : Ptr) : SolanaM Unit := hashWith 32 0 input
def hashAllDataShort (input : Ptr) : SolanaM Unit := hashWith 31 0 input
def hashAllShifted (input : Ptr) : SolanaM Unit := hashWith 32 1 input

/-- The address of the seeds `"AVOT"` and the first `keyLen` bytes of the instruction data.  The buffer holds two pairs,
    the constant at 32, the address at 40 and the bump at 72. -/
@[inline] def vaultWith (ixLen keyLen dataLen : UInt64) (input : Ptr) : SolanaM Unit := do
  let (acc, ix, progId) ← Input.parse1 input
  SolanaM.require ((← AccountView.dataLen acc) ≥ dataLen) Err.invalidAccountData
  SolanaM.require (ix.len ≥ ixLen) Err.invalidInstructionData
  let buf ← stackAlloc 80
  storeU32 buf 32 0x544f5641
  storeU64 buf 0 (buf + 32)
  storeU64 buf 8 4
  storeU64 buf 16 ix.ptr
  storeU64 buf 24 keyLen
  let rc ← tryFindProgramAddress buf 2 progId (buf + 40) (buf + 72)
  SolanaM.require (rc == 0) Err.invalidSeeds
  memcpy (AccountView.dataPtr acc) (buf + 40) 32

def vault (input : Ptr) : SolanaM Unit := vaultWith 32 32 32 input
def vaultIxShort (input : Ptr) : SolanaM Unit := vaultWith 31 32 32 input
def vaultSeedLong (input : Ptr) : SolanaM Unit := vaultWith 32 33 32 input
def vaultDataShort (input : Ptr) : SolanaM Unit := vaultWith 32 32 31 input

open Lean Elab Command in
run_cmd do
  for (src, dst) in [(``Examples.HashCheck.entrypoint, `hashCheckProg), (``hashAll, `hashAllProg),
      (``hashAllDataShort, `hashAllDataShortProg), (``hashAllShifted, `hashAllShiftedProg),
      (``vault, `vaultProg), (``vaultIxShort, `vaultIxShortProg),
      (``vaultSeedLong, `vaultSeedLongProg), (``vaultDataShort, `vaultDataShortProg)] do
    match diagnoseStrict (← getEnv) src {} with
    | .error err => throwError "compiling {src} failed: {repr err}"
    | .ok res =>
      liftTermElabM <| addDecl <| .defnDecl
        { name := `Examples.SliceReadBounds ++ dst
          levelParams := []
          type := mkConst ``LeanSVM.Compiler.Program
          value := toExpr res.optProg
          hints := .abbrev
          safety := .safe }

theorem programs_certified :
    [hashCheckProg, hashAllProg, vaultProg].all (fun p => (certifyReadBounds p).isSome) = true := by
  decide +kernel

theorem short_refused :
    [hashAllDataShortProg, hashAllShiftedProg, vaultIxShortProg, vaultSeedLongProg,
      vaultDataShortProg].all (fun p => (certifyReadBounds p).isNone) = true := by
  decide +kernel

#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.SliceReadBounds."

end Examples.SliceReadBounds

import LeanSVM.Runtime
import LeanSVM.Input
import LeanSVM.Compiler.CertifyDriver
open LeanSVM
namespace Gap

/-- A call with no accounts and 8 bytes of data. -/
@[inline] def call (program : Ptr) (v : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 48
  storeU64 buf 40 v
  storeU64 buf 0 program
  storeU64 buf 8 buf
  storeU64 buf 16 0
  storeU64 buf 24 (buf + 40)
  storeU64 buf 32 8
  let rc ← sysInvokeSignedC buf 0 0 0 0
  SolanaM.require (rc == 0) 3

/-- Any stack buffer, for example the seed table of an address check. -/
@[inline] def scratch : SolanaM Unit := do
  let b ← stackAlloc 64
  storeU64 b 0 7

def fails (input : Ptr) : SolanaM Unit := do
  scratch
  storeU64 input 80 (← getClockSlot)
  call (input + 48) 5

def clockFirst (input : Ptr) : SolanaM Unit := do
  storeU64 input 80 (← getClockSlot)
  scratch
  call (input + 48) 5

def clockLast (input : Ptr) : SolanaM Unit := do
  scratch
  call (input + 48) 5
  storeU64 input 80 (← getClockSlot)

def noCall (input : Ptr) : SolanaM Unit := do
  scratch
  storeU64 input 80 (← getClockSlot)

#eval show Lean.Elab.Command.CommandElabM Unit from do
  for e in [``fails, ``clockFirst, ``clockLast, ``noCall] do
    match LeanSVM.Compiler.compileEntrypointCertifiedStrict (← Lean.getEnv) e with
    | .ok r => IO.println s!"{e}: ok, {r.insns.size} instructions"
    | .error x => IO.println s!"{e}: {x}"
end Gap

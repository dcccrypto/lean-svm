/-
  Three places where the Lean model accepts what mainnet rejects (or the reverse).
  Model side: `lake env lean Examples/ModelGaps.lean` prints the `#eval`s.
  Chain side: build `gapEntry` and run it (accounts: [owned writable, payer, system program]).
-/
import LeanSVM
open LeanSVM

namespace Examples.ModelGaps

/-- data[0] = 0: reassign the owner of an account whose data is not zero.
    1: sha256 over the slice (ptr = 0, len = 4).
    2: grow by 6000, make any CPI, grow by 6000 again. -/
def gapEntry (input : Ptr) : SolanaM Unit := do
  let (a, payer, sys, ix, _pid) ← Input.parse3 input
  let tag ← loadU8 ix.ptr 0
  if tag == 0 then
    storeU64 (AccountView.dataPtr a) 0 0x1234
    let o := AccountView.ownerPtr a
    storeU64 o 0 9; storeU64 o 8 9; storeU64 o 16 9; storeU64 o 24 9
  else if tag == 1 then
    let b ← stackAlloc 48
    storeU64 b 0 0; storeU64 b 8 4
    let rc ← sysSha256 b 1 (b + 16)
    SolanaM.require (rc == 0) Err.invalidArgument
    setReturnData (b + 16) 32
  else
    let n ← AccountView.dataLen a
    storeU64 a 80 (n + 6000)
    CPI.systemTransfer sys payer payer 0
    storeU64 a 80 (n + 12000)

/-! Model side. -/

def prog : List UInt8 := List.replicate 32 7
def acc : Ptr := ACC_MEM_LO + 8
def putOwner (s : SvmState) (p : Ptr) (w : UInt64) : SvmState :=
  (((s.writeU64 p w).writeU64 (p + 8) w).writeU64 (p + 16) w).writeU64 (p + 24) w
def base (len : UInt64) : SvmState :=
  (putOwner { mem := fun _ => 0 } (acc + 40) 0x0707070707070707).writeU64 (acc + 80) len

-- 3a. Owner changed, data[0] = 0x1234: `true` = accepted. Agave: ModifiedProgramId.
#eval ("owner reassigned, data nonzero",
  cpiDirectDiffValid (base 32).mem (((putOwner (base 32) (acc + 40) 9).writeU64 (acc + 88) 0x1234)).mem prog [(acc, true)])
-- 3b. Entry length 32. Baseline refreshed by a CPI at 6032, final 12032. Agave: InvalidRealloc.
#eval ("grown 32 -> 6032 -CPI-> 12032", cpiDirectDiffValid (base 6032).mem (base 12032).mem prog [(acc, true)])
#eval ("grown 32 -> 12032 without a CPI (control)", cpiDirectDiffValid (base 32).mem (base 12032).mem prog [(acc, true)])

-- 4. Null inner slice of length 4. Agave: AccessViolation.
def sliceSt : SvmState := (({ mem := fun _ => 0 } : SvmState).writeU64 0x200000100 0).writeU64 0x200000108 4
#eval ("sha256 of (ptr = 0, len = 4)", match sysSha256 0x200000100 1 0x200000200 sliceSt with
  | .ok rc _ => s!"ok rc={rc}" | .err c _ => s!"err {c}")

-- 2. InitializeAccount3 on a 1000-lamport account whose amount / delegate / close-authority bytes are 0xFF.
def tok : Ptr := ACC_MEM_LO + 8
def ta : Ptr := tok + 20000
def mint : Ptr := ta + 20000
def own : Ptr := mint + 20000
def spl (s : SvmState) (p : Ptr) : SvmState :=
  (((s.writeU64 p 0x93a165d7e1f6dd06).writeU64 (p + 8) 0xac79ebce46e1cbd9).writeU64 (p + 16) 0x91375b5fed85b41c).writeU64
    (p + 24) 0xa900ff7e85f58c3a
def initSt (lam : UInt64) (dirty : UInt8) : SvmState := Id.run do
  let mut s : SvmState := { mem := fun _ => 0, stackSp := 0x200001000 }
  for p in [tok, ta, mint] do s := s.writeU8 p 255
  s := s.writeU8 (ta + 2) 1
  s := spl s (tok + 8)
  s := (spl (s.writeU64 (ta + 8) 1) (ta + 40)).writeU64 (ta + 80) 165
  s := (s.writeU64 (ta + 72) lam)
  s := s.writeU32 (ta + 4) 165
  s := ((spl (s.writeU64 (mint + 8) 2) (mint + 40)).writeU64 (mint + 80) 82).writeU8 (mint + 88 + 45) 1
  for i in [64:165] do if i != 108 then s := s.writeU8 (ta + 88 + UInt64.ofNat i) dirty
  return s
def show2 (lam : UInt64) (dirty : UInt8) : String :=
  match CPI.tokenInitializeAccount3 tok ta mint own (initSt lam dirty) with
  | .ok _ s => s!"ok amount={s.readU64 (ta + 88 + 64)} delegateOpt={s.readU32 (ta + 88 + 72)} closeOpt={s.readU32 (ta + 88 + 129)}"
  | .err c _ => s!"err {c}"
#eval ("InitializeAccount3, 1000 lamports, clean", show2 1000 0)
#eval ("InitializeAccount3, 10 SOL, dirty 0xFF", show2 10000000000 0xFF)

end Examples.ModelGaps

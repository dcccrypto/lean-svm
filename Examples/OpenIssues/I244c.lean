import LeanSVM.Verify.TransactionHandler
import LeanSVM.Verify.DslGenericEntry
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler LeanSVM.Verify.DslGenericEntry
namespace M1

@[noinline] def check8 (a b : AccountView) : SolanaM Unit := do
  SolanaM.require ((← loadU64 (AccountView.dataPtr a) 0) == (← loadU64 (AccountView.dataPtr b) 32)) 1

@[inline, dsl_unroll] def checked {ι : Type} (i j : ι) : Query ι 1 Unit :=
  (do check ((← word i 0) == (← word j 32)) 1 : Query ι 1 Unit).specialize (fun c => check8 (c.slot i) (c.slot j)) rfl

/-- Account 1 holds a key at byte 0. Check account 0 if it has that key, and otherwise the account behind that has it. -/
@[inline, dsl_unroll] def oneOf : Query (Fin 2) 1 Unit := do
  if (← same (.account 0) (.field 1 0)) then checked 0 1
  else findTrailing (.field 1 0) 3 4 {} (checked none (some 1))

@[inline] def h (_ : UInt64) : Handler 1 (Fin 2) 1 UInt64 Unit where
  targets := fun _ => 0
  specs := []
  errAlias := 9
  read := do
    oneOf
    word 0 0
  compute := fun _ _ => Scalar.pure ()
  fields := fun _ a _ _ => Writes.put 0 a Writes.nil
  event := fun _ _ _ => ⟨7, 0, 0, 0, 0⟩

def handle (input : Ptr) : SolanaM Unit := do
  dsl_entry h getClockSlot 2 input
def go (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (handle input) s
end M1

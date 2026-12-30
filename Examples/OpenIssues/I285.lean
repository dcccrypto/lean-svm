import LeanSVM.Program

namespace Repro
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query

@[inline] def two (now : Handler.ClockNow) : Handler 1 (Fin 2) 8 UInt64 Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 8 })]
  errAlias := Err.invalidAccountData
  read := Query.arg 0
  compute := fun _ _ => return ()
  fields := fun _ _ _ _ => Writes.nil |>.put 0 now.slot
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

@[inline] def four (now : Handler.ClockNow) : Handler 1 (Fin 4) 8 UInt64 Unit where
  targets := fun _ => 0
  specs := [(0, { writable := true, owner := .program, minSize := 8 })]
  errAlias := Err.invalidAccountData
  read := Query.arg 0
  compute := fun _ _ => return ()
  fields := fun _ _ _ _ => Writes.nil |>.put 0 now.slot
  event := fun _ _ _ => ⟨1, 0, 0, 0, 0⟩

def twoEntry (input : Ptr) : SolanaM Unit := dsl_entry two Handler.getClockNow Err.invalidAccountData input
def fourEntry (input : Ptr) : SolanaM Unit := dsl_entry four Handler.getClockNow Err.invalidAccountData input

end Repro

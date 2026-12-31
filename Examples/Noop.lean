/-
  Examples.Noop
  A Solana program in Lean 4 that returns 0 and does nothing else.
-/
import LeanSVM

open LeanSVM

namespace Examples.Noop

def entrypoint (_input : Ptr) : SolanaM Unit :=
  pure ()

/-- Formal proof: `Noop.entrypoint` always succeeds (`code = 0`) and never mutates VM state. -/
theorem noop_always_succeeds (input : Ptr) (s : SvmState) :
    SolanaM.runEntry (entrypoint input) s = (0, s) := by
  rfl

end Examples.Noop

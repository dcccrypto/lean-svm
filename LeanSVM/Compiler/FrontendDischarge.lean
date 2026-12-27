/-
  LeanSVM.Compiler.FrontendDischarge (`lean-svm#173`): `NeverErr0`, that a source program never fails with error
  code zero, for the `errNonZero` field of `NamedFrontendTcb`.
-/
import LeanSVM.Compiler.SourceSimKit
import LeanSVM.Compiler.ExecutionContract
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.Compiler.FrontendDischarge

open LeanSVM

/-! ## A source program that never fails with error code zero -/

/-- No run of `m` returns `.err 0`. Lowered code reports code `0` as `Err.customBase`, so
    `ChainRefines.errRefines` needs this. -/
def NeverErr0 {α : Type} (m : SolanaM α) : Prop :=
  ∀ (s : SvmState) (e : UInt64) (s' : SvmState), m s = .err e s' → e ≠ 0

/-- The same action but for its result has the same errors. -/
theorem NeverErr0.of_dropped {α : Type} {g : SolanaM α} {f : SolanaM Unit}
    (h : (g >>= fun _ => SolanaM.pure ()) = (f >>= fun _ => SolanaM.pure ())) (hg : NeverErr0 g) : NeverErr0 f := by
  intro s e s' hf
  have hs := congrFun h s
  change SolanaM.bind _ _ _ = SolanaM.bind _ _ _ at hs
  simp only [SolanaM.bind, hf] at hs
  cases hgs : g s <;> rw [hgs] at hs <;> cases hs
  exact hg _ _ _ hgs

theorem NeverErr0.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NeverErr0 m) (hf : ∀ a, NeverErr0 (f a)) : NeverErr0 (SolanaM.bind m f) := by
  intro s e s' h
  unfold SolanaM.bind at h
  cases hC : m s with
  | ok a s1 =>
    rw [hC] at h
    exact hf a s1 e s' h
  | err e1 s1 =>
    rw [hC] at h
    cases h
    exact hm s _ _ hC

theorem NeverErr0.bindM {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NeverErr0 m) (hf : ∀ a, NeverErr0 (f a)) : NeverErr0 (m >>= f) :=
  NeverErr0.bind hm hf

theorem NeverErr0.fail {α : Type} {code : UInt64} (hc : code ≠ 0) :
    NeverErr0 (SolanaM.fail code : SolanaM α) := by
  intro s e s' h
  cases h
  exact hc

end LeanSVM.Compiler.FrontendDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.FrontendDischarge."

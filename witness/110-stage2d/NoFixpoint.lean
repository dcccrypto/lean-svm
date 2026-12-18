import LeanSVM.Compiler.StrictElfDischarge
set_option autoImplicit false
namespace NoFix
open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.SpillTransfer LeanSVM.Compiler.SpillReachability

/-- Stage 2C transfer (SpillTransfer.lean:195-197): `inputPtr + range`. -/
example (l1 h1 l2 h2 : Int) (h : 0 ≤ l2 ∧ 0 ≤ 0x400000000 + l1 ∧ 0x400000000 + h1 + h2 < 2 ^ 64) :
    spillBinTransfer .add64 (.inputPtr l1 h1) (.range l2 h2) = .inputPtr (l1 + l2) (h1 + h2) := by
  simp [spillBinTransfer, spillAddr, h.1, h.2.1]
  have := h.2.2
  omega

/-- The cursor of an account walk is `cursor' = cursor + stride`, stride in `[0, H]`, `H > 0`.
    No abstract value `inputPtr x y` is stable under it: `cursor' ≤ cursor` never holds, so no loop-header
    environment can be a fixed point for a back-edge carrying `cursor'` (edge check = `SpillVal.le`). -/
theorem no_fixpoint_inputPtr_stride (x y H : Int) (hH : 0 < H) :
    SpillVal.le (spillBinTransfer .add64 (.inputPtr x y) (.range 0 H)) (.inputPtr x y) = false := by
  unfold spillBinTransfer
  simp only [spillAddr]
  split
  · simp [SpillVal.le, spillAddr]; omega
  · simp [SpillVal.le, spillAddr]

#print axioms no_fixpoint_inputPtr_stride
end NoFix

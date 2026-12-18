import LeanSVM.Compiler.StrictElfDischarge
set_option autoImplicit false
namespace NoFix
open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.SpillTransfer LeanSVM.Compiler.SpillReachability

/-- Re-proved at lean-svm 8657f48 (`spillBinTransfer` now has walk cases first). The cursor of a
    non-walk account walk is `cursor' = cursor + stride`, stride in `[0, H]`, `H > 0`; no `inputPtr x y`
    is stable under it, so no loop-header environment is a fixed point (edge check = `SpillVal.le`). -/
theorem no_fixpoint_inputPtr_stride (x y H : Int) (hH : 0 < H) :
    SpillVal.le (spillBinTransfer .add64 (.inputPtr x y) (.range 0 H)) (.inputPtr x y) = false := by
  have hT : spillBinTransfer .add64 (.inputPtr x y) (.range 0 H) =
      (if (decide (0 ≤ (0 : Int)) && decide (0 ≤ 0x400000000 + x) && decide (0x400000000 + y + H < 2 ^ 64))
       then SpillVal.inputPtr (x + 0) (y + H) else .unknown) := rfl
  rw [hT]
  split
  · simp [SpillVal.le, spillAddr]; omega
  · simp [SpillVal.le, spillAddr]

#print axioms no_fixpoint_inputPtr_stride
end NoFix

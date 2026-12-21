import LeanSVM.Compiler.DataLenBoundsVC

/-!
# Witness: `checkDataLenBounds` (#136) accepts no handler that reads its instruction data

`PtrKind.ixData` is produced only from `.ixData` itself (`DataLenBoundsVC.lean:285-289, 308-310`).
The entry ABI check forces every entry parameter after the input pointer to `.unknown`
(`checkEntryAbi`, `:529-535`), the input pointer itself admits only the 8-byte account-count read
(`checkMemAccess`, `:219-220`), and `checkMemAccess` rejects any access through `.unknown` (`:245`).
So both ways a program reaches its instruction data fail:

* via the second entry register (the instruction-data pointer): `ixParamProg` reads `ix[0]` and gets
  no certificate (`ixParam_synth_none`); `entryAbi_forces_unknown` + `unknown_access_rejected` show
  no hand-written certificate can admit it either;
* via the input buffer (zero accounts, `ix_len` at `input + 8`): `input_ptr_only_count`.
-/
set_option autoImplicit false

namespace LeanSVM.Compiler.DataLenBounds.IxReadWitness

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler
open LeanSVM.Compiler.DataLenBounds

def ixParamProg : Program where
  entry := {
    name := "ix_param_reader"
    params := #[0, 1]
    blocks := #[
      { id := 0
        stmts := #[.load .b8 2 1 0]
        term := .ret 2 } ] }
  rodata := ByteArray.empty

theorem ixParam_synth_none : synthDataLenBoundsCert ixParamProg = none := by decide

/-- Any entry certificate accepted by the ABI check types the instruction-data register `.unknown`. -/
theorem entryAbi_forces_unknown (ecert : FuncDataLenCert)
    (h : checkEntryAbi ixParamProg.entry ecert = true) : ecert.paramKinds[1]! = .unknown := by
  simp only [checkEntryAbi, ixParamProg, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨_, _⟩, _⟩, h2⟩ := h
  simp only [show (#[(0 : VReg), 1] : Array VReg).size = 2 from rfl] at h2
  simp at h2
  exact h2.2

/-- Every access through an `.unknown` pointer is rejected. -/
theorem unknown_access_rejected (env : DataLenEnv) (isWrite : Bool) (disp : Int) (w : Nat) :
    checkMemAccess env isWrite .unknown disp w = false := rfl

/-- The input pointer admits only the 8-byte read at offset 0 (the account count). -/
theorem input_ptr_only_count (env : DataLenEnv) :
    checkMemAccess env false .inputPtr 8 8 = false := by simp [checkMemAccess]

#print axioms ixParam_synth_none
#print axioms entryAbi_forces_unknown
#print axioms unknown_access_rejected
#print axioms input_ptr_only_count

end LeanSVM.Compiler.DataLenBounds.IxReadWitness

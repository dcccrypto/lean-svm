import LeanSVM.Verify.DslCalleeCompIff

/-!
`CalleeIffContract.iff` quantifies over every CPI handler, so it also holds for one that rejects every CPI.
Then `Enabled` implies that the callee succeeds without any CPI, and no SPL-paying callee has a contract with
an enabled valid input.
-/
namespace Witness.CalleeIffNoCpi
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.DslCalleeCompIff

/-- A runtime in which every CPI fails. -/
def rejectAll : VerifyCpiHandler := fun mem _ => (1, mem)

/-- Any enabled valid input of any contract succeeds although every CPI fails. -/
theorem enabled_without_cpi {ι : Type} (K : CalleeIffContract ι) {c : Chain} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {x : Query.Inputs ι} (valid : K.Valid c ms sg ix x) (en : K.Enabled x) :
    ∃ post, K.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix K.programId rejectAll) = .ok () post :=
  (K.iff c ms sg ix rejectAll x valid).1.mpr en

/-- A CPI under `rejectAll` never succeeds. -/
theorem cpi_aborts (i a n s m : UInt64) (st : SvmState) (h : st.cpiHandler = rejectAll) (rc : UInt64)
    (t : SvmState) : sysInvokeSignedC i a n s m st ≠ .ok rc t := by
  intro run
  cases st
  dsimp only at h
  subst h
  unfold sysInvokeSignedC at run
  split at run
  · cases run
  · dsimp only at run
    split at run
    · cases run
    · split at run
      · cases run
      · cases run

/-- A callee that runs some checks and writes (`pre`), makes a CPI (a TransferChecked, for example), and goes on. -/
def paying {α : Type} (pre : Ptr → SolanaM α) (args : α → UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (rest : α → UInt64 → SolanaM Unit) : Ptr → SolanaM Unit := fun input =>
  pre input >>= fun v => sysInvokeSignedC (args v).1 (args v).2.1 (args v).2.2.1 (args v).2.2.2.1 (args v).2.2.2.2 >>= rest v

/-- Every contract of such a callee is disabled on every valid input, so `composedStep_iff` over it proves only
rejections. `keeps`: the part before the CPI does not replace the runtime. -/
theorem paying_never_enabled {ι α : Type} (K : CalleeIffContract ι) {pre : Ptr → SolanaM α} {args}
    {rest : α → UInt64 → SolanaM Unit}
    (keeps : ∀ p s v t, pre p s = .ok v t → t.cpiHandler = s.cpiHandler)
    (pays : K.dispatch = paying pre args rest) {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray}
    {x : Query.Inputs ι} (valid : K.Valid c ms sg ix x) : ¬ K.Enabled x := by
  intro en
  obtain ⟨post, run⟩ := enabled_without_cpi K valid en
  rw [pays] at run
  change SolanaM.bind _ _ _ = _ at run
  unfold SolanaM.bind at run
  split at run
  · next v t hp =>
    change SolanaM.bind _ _ _ = _ at run
    unfold SolanaM.bind at run
    split at run
    · next rc u hc => exact cpi_aborts _ _ _ _ _ t (keeps _ _ _ _ hp) rc u hc
    · cases run
  · cases run

#print axioms enabled_without_cpi
#print axioms paying_never_enabled
end Witness.CalleeIffNoCpi

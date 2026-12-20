import LeanSVM.Verify.VerifiedCpiHandlerTest
import LeanSVM.Verify.MessageLayer

/-!
Repro: `VerifiedCloseHandler` (`demoClose`, unchanged) inside a multi-instruction transaction.

`execCompiledIx` (MessageLayer.lean) runs `commitTx` after EVERY instruction, and `commitTx` reaps
writable accounts with 0 lamports to `none`. Agave reaps only when the transaction commits; until then a
closed account keeps its owner and data. So in the model, after `[close, SystemProgram.transfer]` the
receipt can never come back as a `closePid`-owned account with nonzero data (`AgaveExternalIxStep.assignZeroInit`),
while LiteSVM (live mainnet feature set) shows exactly that.

Uses only `demoClose`, `demoClose_safe`, `demoClose_bounded`, `demoCloseEntry` from Toly's
`VerifiedCpiHandlerTest`. The receipt is 16 bytes (minSize is 8): magic at 0, payload at 8.
-/
set_option autoImplicit false

namespace Examples.DslCloseRevival

open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.HandlerContract
open LeanSVM.Verify.ConstructiveChainAuto LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.VerifiedCpiHandlerTest

/-- `demoClose` with its `AccountSpec` guards written out as raw `Query` checks (same order, same error
    codes). `lean-svm build` rejects every DSL-built entry (`parsePrefixStrict` / `AccountSpec.check`),
    so this is the compilable stand-in. `closeHand_eval_eq` proves it has exactly `demoClose`'s `eval`
    (hence the same `model`), so every `demoClose` theorem statement applies to it verbatim. -/
@[inline] def closeHand : Query.Close (Fin 2) 0 Unit Unit where
  target := 0
  dest := 1
  read := do
    Query.check (← Query.writable 0) Err.invalidAccountData
    Query.check (← Query.same (.owner 0) .program) Err.illegalOwner
    Query.check ((← Query.size 0) >= 8) Err.invalidAccountData
    Query.check ((← Query.word 0 0) == RECEIPT_MAGIC) Err.invalidAccountData
    Query.check (← Query.writable 1) Err.invalidAccountData
    Query.check (← Query.signer 1) Err.missingRequiredSignature
    Query.check (!(← Query.same (.account 0) (.account 1))) Err.invalidAccountData
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ => Writes.put 0 0 Writes.nil
  event := fun _ _ _ lam => ⟨99, lam, 0, 0, 0⟩

theorem closeHand_read_ok_iff (x : Query.Inputs (Fin 2)) :
    closeHand.read.eval x = .ok () ↔ demoClose.toClose.read.eval x = .ok () := by
  rw [show demoClose.toClose.read = guardedRead demoClose.specs demoClose.errAlias demoClose.distinct
    demoClose.read from rfl, guardedRead_eval_ok_iff]
  simp only [demoClose, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  rw [← AccountSpec.check_eval_ok_iff (l := 0) 0 receiptSpec x, ← AccountSpec.check_eval_ok_iff (l := 0) 1 destSpec x]
  simp [closeHand, AccountSpec.check, receiptSpec, destSpec, query_bind, Query.check, Query.writable,
    Query.signer, Query.same, Query.size, Query.word, Key.get, Pure.pure, Query.pure]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6⟩, of_decide_eq_false h7⟩
  · rintro ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6⟩, h7⟩
    exact ⟨h1, h2, h3, h4, h5, h6, decide_eq_false h7⟩

private theorem contract_congr {t d : Pubkey} {l : UInt64} {a b : Except UInt64 Contract.Words}
    (h : ∀ fs, a = .ok fs ↔ b = .ok fs) : Query.Close.contract t d l a = Query.Close.contract t d l b := by
  cases a with
  | ok fs => rw [(h fs).mp rfl]
  | error e =>
    cases b with
    | ok fs => exact absurd ((h fs).mpr rfl) (by simp)
    | error e' => rfl

/-- Same `model` as `demoClose` on every input and slot. -/
theorem closeHand_model_eq (x : Query.Inputs (Fin 2)) (slot : UInt64) :
    closeHand.model x slot = demoClose.model x slot := by
  unfold VerifiedCloseHandler.model Query.Close.model
  refine contract_congr fun fs => ?_
  rw [Query.Close.eval_ok, Query.Close.eval_ok]
  constructor
  · rintro ⟨h1, h2, v, hv, b, hb, hf⟩
    cases v; cases b
    exact ⟨h1, h2, (), (closeHand_read_ok_iff x).mp hv, (), rfl, hf⟩
  · rintro ⟨h1, h2, v, hv, b, hb, hf⟩
    cases v; cases b
    exact ⟨h1, h2, (), (closeHand_read_ok_iff x).mpr hv, (), rfl, hf⟩

/-- The repro ELF: strict 2-account parse, then `closeHand.run` with no clock (slot 0, as `entryNoClock`). -/
@[inline] def entrypoint (input : Ptr) : SolanaM Unit := do
  let (a0, a1, ix, pid) ← LeanSVM.Input.parseStrict2 input Err.invalidAccountData
  let slot (i : Fin 2) : AccountView := match i with
    | ⟨0, _⟩ => a0
    | _ => a1
  closeHand.run (Pure.pure 0) ⟨slot, ix, pid⟩

def PAYLOAD : UInt64 := 0x0807060504030201

def receiptKey : Pubkey := ⟨41, 0, 0, 0⟩
def destKey : Pubkey := ⟨42, 0, 0, 0⟩
def closePid : Pubkey := ⟨40, 0, 0, 0⟩

/-- 16-byte receipt: `RECEIPT_MAGIC` at 0, `PAYLOAD` at 8. -/
def receiptData : ByteArray := ⟨(u64ToLeBytes RECEIPT_MAGIC ++ u64ToLeBytes PAYLOAD).toArray⟩

theorem receiptData_size : receiptData.size = 16 := rfl
theorem receiptData_magic : byteArrayReadU64 receiptData 0 = RECEIPT_MAGIC := by decide
theorem receiptData_payload_byte8 : byteArrayRead receiptData 8 = 1 := by decide

def chain0 : Chain where
  accts := fun k =>
    if k = receiptKey then some { key := receiptKey, owner := closePid, lamports := 2000, data := receiptData }
    else if k = destKey then some { key := destKey, owner := systemProgId, lamports := 500, data := ByteArray.empty }
    else none
  slot := 0
  keysConsistent := by
    intro k a h
    by_cases h1 : k = receiptKey
    · subst h1
      simp only [↓reduceIte, Option.some.injEq] at h
      exact h ▸ rfl
    · by_cases h2 : k = destKey
      · subst h2
        simp only [h1, ↓reduceIte, Option.some.injEq] at h
        exact h ▸ rfl
      · simp [h1, h2] at h

def closeMetas : List TxAccMeta :=
  [{ key := receiptKey, isWritable := true }, { key := destKey, isWritable := true }]

theorem setup (sg : List Pubkey) : LocalTxSetup chain0 closeMetas sg ByteArray.empty closePid := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro m hm
  simp only [closeMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · simp [chain0, Chain.acctOrEmpty, receiptData_size, MAX_PERMITTED_DATA_LENGTH]
  · have hNe : destKey ≠ receiptKey := by decide
    simp [chain0, Chain.acctOrEmpty, hNe]

/-- Step 1 (model): `demoCloseEntry` succeeds on the 16-byte receipt and the per-instruction commit
    reaps the receipt to `none`. Same proof route as Toly's `demoClose_nonvacuous_ok`. -/
theorem close_reaps :
    (executeChainTxn chain0 closePid demoCloseEntry closeMetas [destKey] ByteArray.empty).accts receiptKey = none := by
  let c := chain0
  let S := setup [destKey]
  let P : StrictInput.Prefix 2 c closeMetas [destKey] ByteArray.empty closePid := StrictInput.Prefix.ofLocal 2 S
  let x := Query.inputs c closeMetas [destKey] ByteArray.empty closePid (prefixIndex 2 (by decide))
  have hVer := demoClose.verify_prefix_noClock demoClose_safe demoClose_bounded P Err.invalidAccountData
    STACK_MEM_HI (by decide)
  have hVal : (demoClose.model x 0).Validates (fun _ _ => False) ⟨closePid, closeMetas, [destKey]⟩ c
      (demoCloseEntry ACC_MEM_LO (serializeTx c closeMetas [destKey] ByteArray.empty closePid)) := hVer.valid
  have hNe : destKey ≠ receiptKey := by decide
  have hEval : demoClose.eval x 0 = .ok [(0, 0)] := by
    rw [VerifiedCloseHandler.eval, Query.Close.eval_ok]
    refine ⟨by decide, ?_, (), ?_, (), rfl, rfl⟩
    · simp [x, Query.inputs, prefixIndex, closeMetas, c, chain0, Chain.acctOrEmpty, hNe,
        demoClose, VerifiedCloseHandler.toClose]
    · rw [VerifiedCloseHandler.toClose, guardedRead_eval_ok_iff]
      refine ⟨fun p hp => ?_, fun p hp => ?_, rfl⟩
      · simp only [demoClose, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · refine ⟨(fun _ => by decide), (fun h => by cases h), ?_, ?_, ?_, (fun _ _ h => by cases h)⟩
          · simp [x, Query.inputs, prefixIndex, closeMetas, c, chain0, Chain.acctOrEmpty, receiptSpec]
          · intro _
            simp [x, Query.inputs, prefixIndex, closeMetas, c, chain0, Chain.acctOrEmpty,
              receiptData_size, receiptSpec]
          · intro off exp hEq
            cases hEq
            simpa [x, Query.inputs, prefixIndex, closeMetas, c, chain0, Chain.acctOrEmpty] using
              receiptData_magic
        · refine ⟨(fun _ => by decide), (fun _ => by decide), trivial, (fun h => absurd h (by decide)),
            (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
      · simp only [demoClose, List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        decide
  have hOut := Contract.refines hVal
  have hLive : (c.acctOrEmpty (x.key demoClose.dest)).lamports +
      (c.acctOrEmpty (x.key demoClose.target)).lamports ≠ 0 := by
    simp [x, Query.inputs, prefixIndex, closeMetas, c, chain0, Chain.acctOrEmpty, hNe, demoClose]
  obtain ⟨_, hReap, _, _, _⟩ :=
    demoClose.outcome_reclaimed demoClose_safe (prefixIndex 2 (by decide)) 0 hEval hLive hOut
  exact hReap

/-- The two-instruction message `[demoClose(receipt, dest), SystemProgram ix]`. Keys: dest (signer, writable),
    receipt (writable), closePid, system program (read-only). -/
def msg (sysData : ByteArray) : SolanaMessage where
  numRequiredSignatures := 1
  numReadonlySigned := 0
  numReadonlyUnsigned := 2
  accountKeys := [destKey, receiptKey, closePid, systemProgId]
  instructions := [⟨2, [1, 0], ByteArray.empty⟩, ⟨3, [0, 1], sysData⟩]

theorem closeIx_metas (sysData : ByteArray) :
    toTxAccMetas (msg sysData) ⟨2, [1, 0], ByteArray.empty⟩ = closeMetas := rfl

theorem msg_signers (sysData : ByteArray) : msgSigners (msg sysData) = [destKey] := rfl

/-- **Model claim (kernel-checked).** For every `extExec` that satisfies lean-svm's own external-step
    soundness premise (`AgaveExternalIxStep`, as required by `execCompiledIxs_refines_extendedChainTrace`),
    if the message `[close, system ix]` succeeds in the model then the receipt is NOT a `closePid`-owned
    account with any nonzero byte. LiteSVM: it is `closePid`-owned and bytes 8..15 still hold `PAYLOAD`. -/
theorem model_forbids_revival (sysData : ByteArray)
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners : Pubkey → Prop}
    (extExec : Pubkey → Chain → List TxAccMeta → List Pubkey → ByteArray → Option Chain)
    (hExtSound : ∀ extPid c1 metas signers ixData c2, extPid ≠ closePid →
      extExec extPid c1 metas signers ixData = some c2 →
      AgaveExternalIxStep extPid isOffCurve isProgPda allowedSigners c1 c2)
    (cF : Chain)
    (hRun : execCompiledIxs closePid demoCloseEntry defaultCpiHandler extExec (msg sysData) chain0
      (msg sysData).instructions = some cF) :
    ∀ a, cF.accts receiptKey = some a → a.owner = closePid → ∀ i, i < a.data.size → byteArrayRead a.data i = 0 := by
  intro a hA hOwn i hi
  have hNone : (executeChainTxn chain0 closePid demoCloseEntry closeMetas [destKey] ByteArray.empty).accts
      receiptKey = none := close_reaps
  have hPid1 : (ixProgramId (msg sysData) ⟨2, [1, 0], ByteArray.empty⟩ == closePid) = true := rfl
  have hPid2 : (ixProgramId (msg sysData) ⟨3, [0, 1], sysData⟩ == closePid) = false := rfl
  have hNe2 : ixProgramId (msg sysData) ⟨3, [0, 1], sysData⟩ ≠ closePid := by
    intro h; rw [h] at hPid2; exact absurd hPid2 (by simp)
  -- Instruction 1 in the model is exactly the per-instruction commit `executeChainTxn`.
  have hFirst : execCompiledIx closePid demoCloseEntry defaultCpiHandler extExec (msg sysData) chain0
      ⟨2, [1, 0], ByteArray.empty⟩ =
      match demoCloseEntry ACC_MEM_LO (serializeTx chain0 closeMetas [destKey] ByteArray.empty closePid) with
      | .ok () sPost => some (commitTx chain0 closeMetas [destKey] sPost)
      | .err _ _ => none := by
    unfold execCompiledIx
    simp only [hPid1, ↓reduceIte, closeIx_metas, msg_signers, serializeTxWithCpi_default]
    cases hX : demoCloseEntry ACC_MEM_LO (serializeTx chain0 closeMetas [destKey] ByteArray.empty closePid) with
    | ok u t => cases u; rfl
    | err => rfl
  change (match execCompiledIx closePid demoCloseEntry defaultCpiHandler extExec (msg sysData) chain0
      ⟨2, [1, 0], ByteArray.empty⟩ with
    | none => none
    | some c1 => execCompiledIxs closePid demoCloseEntry defaultCpiHandler extExec (msg sysData) c1
        [⟨3, [0, 1], sysData⟩]) = some cF at hRun
  rw [hFirst] at hRun
  cases hR : demoCloseEntry ACC_MEM_LO (serializeTx chain0 closeMetas [destKey] ByteArray.empty closePid) with
  | err e t => rw [hR] at hRun; cases hRun
  | ok u sPost =>
    cases u
    rw [hR] at hRun
    have hC1 : executeChainTxn chain0 closePid demoCloseEntry closeMetas [destKey] ByteArray.empty =
        commitTx chain0 closeMetas [destKey] sPost := by
      simp only [executeChainTxn, hR]
    rw [hC1] at hNone
    dsimp only at hRun
    unfold execCompiledIxs execCompiledIx at hRun
    simp only [hPid2, Bool.false_eq_true, ↓reduceIte] at hRun
    cases hE : extExec (ixProgramId (msg sysData) ⟨3, [0, 1], sysData⟩) (commitTx chain0 closeMetas [destKey] sPost)
        (toTxAccMetas (msg sysData) ⟨3, [0, 1], sysData⟩) (msgSigners (msg sysData)) sysData with
    | none => rw [hE] at hRun; cases hRun
    | some c2 =>
      rw [hE] at hRun
      simp only [execCompiledIxs, Option.some.injEq] at hRun
      subst hRun
      have hStep := hExtSound _ _ _ _ _ _ hNe2 hE
      exact hStep.assignZeroInit closePid receiptKey a (Ne.symm hNe2) (Or.inl hNone) hA hOwn i hi

end Examples.DslCloseRevival

#print axioms Examples.DslCloseRevival.model_forbids_revival
#print axioms Examples.DslCloseRevival.close_reaps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Examples.DslCloseRevival."

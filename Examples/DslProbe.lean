import LeanSVM.Verify.VerifiedCpiHandlerTest
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.VerifiedCpiHandler LeanSVM.Verify.VerifiedCpiHandlerTest
namespace Examples.DslProbe

/-- V1: match-based slot table, full DSL `demoClose.run`. -/
@[inline] def entryV1 (input : Ptr) : SolanaM Unit := do
  let (a0, a1, ix, pid) ← LeanSVM.Input.parseStrict2 input Err.invalidAccountData
  let slot (i : Fin 2) : AccountView := match i with
    | ⟨0, _⟩ => a0
    | _ => a1
  demoClose.run noClock ⟨slot, ix, pid⟩

/-- V2: same, but bypass `checkSpecs`/`checkDistinct` (use the underlying `Query.Close` with read = specs inlined by hand). -/
@[inline] def closeNoSpecs : Query.Close (Fin 2) 0 Unit Unit where
  target := 0
  dest := 1
  read := Pure.pure ()
  compute := fun _ _ => Pure.pure ()
  fields := fun _ _ _ => Writes.put 0 0 Writes.nil
  event := fun _ _ _ lam => ⟨99, lam, 0, 0, 0⟩

@[inline] def entryV2 (input : Ptr) : SolanaM Unit := do
  let (a0, a1, ix, pid) ← LeanSVM.Input.parseStrict2 input Err.invalidAccountData
  let slot (i : Fin 2) : AccountView := match i with
    | ⟨0, _⟩ => a0
    | _ => a1
  closeNoSpecs.run (Pure.pure 0) ⟨slot, ix, pid⟩

/-- V3: one spec check only (`(receiptSpec).check 0`), to see whether `AccountSpec.check` compiles. -/
@[inline] def entryV3 (input : Ptr) : SolanaM Unit := do
  let (a0, a1, ix, pid) ← LeanSVM.Input.parseStrict2 input Err.invalidAccountData
  let slot (i : Fin 2) : AccountView := match i with
    | ⟨0, _⟩ => a0
    | _ => a1
  ((receiptSpec.check (l := 0) 0).run ⟨slot, ix, pid⟩)


@[inline, reducible] def receiptSpecI : AccountSpec (Fin 2) where
  writable := true
  owner    := .program
  minSize  := 8
  magic    := some (0, RECEIPT_MAGIC)

@[inline, reducible] def destSpecI : AccountSpec (Fin 2) where
  writable := true
  signer   := true

@[inline, reducible] def demoCloseI : VerifiedCloseHandler (Fin 2) 0 Unit Unit where
  target   := 0
  dest     := 1
  specs    := [(0, receiptSpecI), (1, destSpecI)]
  distinct := [(0, 1)]
  read     := Pure.pure ()
  compute  := fun _ _ => Pure.pure ()
  fields   := fun _ _ _ => Writes.put 0 0 Writes.nil
  event    := fun _ _ _ lam => ⟨99, lam, 0, 0, 0⟩

/-- V4: @[inline, reducible] copy of `demoClose`, parseStrict2 + match slot. -/
@[inline] def entryV4 (input : Ptr) : SolanaM Unit := do
  let (a0, a1, ix, pid) ← LeanSVM.Input.parseStrict2 input Err.invalidAccountData
  let slot (i : Fin 2) : AccountView := match i with
    | ⟨0, _⟩ => a0
    | _ => a1
  demoCloseI.run noClock ⟨slot, ix, pid⟩

/-- V5: @[inline] copy through the DSL's own `entryNoClock` (parsePrefixStrict). -/
@[inline] def entryV5 (input : Ptr) : SolanaM Unit := demoCloseI.entryNoClock Err.invalidAccountData input


/-- V6: inline specs, `if` slot. -/
@[inline] def entryV6 (input : Ptr) : SolanaM Unit := do
  let (a0, a1, ix, pid) ← LeanSVM.Input.parseStrict2 input Err.invalidAccountData
  demoCloseI.run noClock ⟨fun i => if i.val = 0 then a0 else a1, ix, pid⟩

/-- V7: V2 (no DSL guards) + hand-written equivalent of the two specs via raw Query primitives. -/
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

@[inline] def entryV7 (input : Ptr) : SolanaM Unit := do
  let (a0, a1, ix, pid) ← LeanSVM.Input.parseStrict2 input Err.invalidAccountData
  let slot (i : Fin 2) : AccountView := match i with
    | ⟨0, _⟩ => a0
    | _ => a1
  closeHand.run (Pure.pure 0) ⟨slot, ix, pid⟩

end Examples.DslProbe

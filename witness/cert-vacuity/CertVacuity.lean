/-
CertVacuity.lean -- kernel-checked obstructions to inhabiting `FullReplayCertificate` (direct ABI) and
`FullCursorReplayCertificate` (cursor-scratch ABI), independent of lean-svm#74.

Checked at: aeyakovenko/lean-svm 6a6c975 (main); aeyakovenko/percolator-lean 338740e (pins lean-svm 69cb22d).
Run:   cd lean-svm && lake build LeanSVM.Compiler.StrictElfDischargeCursor && lake env lean CertVacuity.lean
       (or in percolator-lean: lake env lean CertVacuity.lean)
Axioms: [propext, Classical.choice, Quot.sound] (two Part B theorems use a subset); no `sorry`.

What is kernel-checked here is generic ("no certificate exists for any program that ...", Parts A, B-checker, D)
or about the per-input premise `hSrc : CursorSourceObligations ..` (Part C: `hSrc` is False at any reached
stack-buffer `rawLoad*`; this does not say that no certificate exists), or is stated on small programs with the
exact shape of the compiled ones (Part B). That the 12 real ELFs have these shapes is measured separately
(CONSOLIDATED.md table), not proved in Lean. Not checked in Lean: that a real ELF's CPI site is reached by a
concrete input.

Part A (`FullCursorReplayVacuityWitness`): hostSafe vs HostMemoryContract.baselineNone (any reachable
        sol_invoke_signed_c), x.ptr unconstrained, 9/17 supportedHostSyscalls -> False, rodata + syscall.
Part B (`WitnessW1`): SpillReachability: one fixed hfc.sp per helper (multi-depth), `.inputPtr + unknown`
        (parseIxOnly), frameSpillPrivate union, direct-ABI frameLo = 0x300000000 / backendPrivate.
Part C (`WitnessW3`): CursorSourceObligations.acc (BoundaryAddrsInAccountMem) and lowerPrivate are False at any
        reached stack-buffer rawLoad* / stack-descriptor sol_sha256.
Part D (`WitnessW2`): concrete 1-block programs for A (Reach discharged), memset/rodata/unsupported cases.
-/
import LeanSVM.Compiler.StrictElfDischarge
import LeanSVM.Compiler.StrictElfDischargeCursor

set_option autoImplicit false

/-! ============ Part A ============ -/
namespace FullCursorReplayVacuityWitness

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramBlockRefinement
open LeanSVM.Compiler.ProgramCallRefinement LeanSVM.Compiler.CertifiedAdmissibility
open LeanSVM.Compiler.ExecutionContract LeanSVM.Compiler.RuntimeFrameSafety
open LeanSVM.Compiler.SpillReachability LeanSVM.Compiler.RuntimeHostSafety
open LeanSVM.Compiler.RuntimeHostHandlers LeanSVM.Compiler.MachineReplay
open LeanSVM.Compiler.StrictElfDischarge LeanSVM.Compiler.StrictElfDischargeCursor

/-! ## 1. CPI Uninhabitability (`HostMemoryContract.baselineNone`) -/

private def setBase (env : SvmMeta) (b : Option (UInt64 → UInt8)) : SvmMeta :=
  { env with cpiBaselineMem := b }

private def setBaseState (s : SvmState) (b : Option (UInt64 → UInt8)) : SvmState :=
  { s with cpiBaselineMem := b }

private theorem ofMemMeta_setBase (mem : UInt64 → UInt8) (md : SvmMeta) (b : Option (UInt64 → UInt8)) :
    SvmState.ofMemMeta mem (setBase md b) = setBaseState (SvmState.ofMemMeta mem md) b := rfl

private theorem toMeta_setBaseState (s : SvmState) (b : Option (UInt64 → UInt8)) :
    (setBaseState s b).toMeta = setBase s.toMeta b := rfl

private theorem mem_setBaseState (s : SvmState) (b : Option (UInt64 → UInt8)) :
    (setBaseState s b).mem = s.mem := rfl

private theorem writeU8_setBaseState (s : SvmState) (b : Option (UInt64 → UInt8)) (a : UInt64) (v : UInt8) :
    (setBaseState s b).writeU8 a v = setBaseState (s.writeU8 a v) b := rfl

private theorem writeU16_setBaseState (s : SvmState) (b : Option (UInt64 → UInt8)) (a : UInt64) (v : UInt16) :
    (setBaseState s b).writeU16 a v = setBaseState (s.writeU16 a v) b := by
  simp only [SvmState.writeU16, writeU8_setBaseState]

private theorem writeU32_setBaseState (s : SvmState) (b : Option (UInt64 → UInt8)) (a : UInt64) (v : UInt32) :
    (setBaseState s b).writeU32 a v = setBaseState (s.writeU32 a v) b := by
  simp only [SvmState.writeU32, writeU16_setBaseState]

private theorem writeU64_setBaseState (s : SvmState) (b : Option (UInt64 → UInt8)) (a : UInt64) (v : UInt64) :
    (setBaseState s b).writeU64 a v = setBaseState (s.writeU64 a v) b := by
  simp only [SvmState.writeU64, writeU32_setBaseState]

private theorem writeBytes_setBaseState (s : SvmState) (b : Option (UInt64 → UInt8)) (a : UInt64) (bs : List UInt8) :
    (setBaseState s b).writeBytes a bs = setBaseState (s.writeBytes a bs) b := by
  induction bs generalizing s a with
  | nil => rfl
  | cons x xs ih =>
    simp only [SvmState.writeBytes, writeU8_setBaseState]
    exact ih _ _

private theorem readU8_setBaseState (s : SvmState) (b : Option (UInt64 → UInt8)) (a : UInt64) :
    (setBaseState s b).readU8 a = s.readU8 a := rfl

private theorem readBytes_setBaseState (s : SvmState) (b : Option (UInt64 → UInt8)) (a : UInt64) (n : Nat) :
    (setBaseState s b).readBytes a n = s.readBytes a n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.readBytes, readU8_setBaseState]
    rw [ih]

private theorem readU64_setBaseState (s : SvmState) (b : Option (UInt64 → UInt8)) (a : UInt64) :
    (setBaseState s b).readU64 a = s.readU64 a := rfl

private theorem readSliceVec_setBaseState (s : SvmState) (b : Option (UInt64 → UInt8)) (a : UInt64) (n : Nat) :
    (setBaseState s b).readSliceVec a n = s.readSliceVec a n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.readSliceVec, readU64_setBaseState, readBytes_setBaseState]
    rw [ih]

private theorem memcmpLoop_setBaseState (s : SvmState) (b : Option (UInt64 → UInt8))
    (a c : UInt64) (n : Nat) (i : UInt64) :
    (setBaseState s b).memcmpLoop a c n i = s.memcmpLoop a c n i := by
  induction n generalizing i with
  | zero => rfl
  | succ k ih =>
    simp only [SvmState.memcmpLoop, readU8_setBaseState]
    rw [ih]
    rfl

private theorem sysMemcpy_loop_setBaseState (dst src len : UInt64) (i : Nat) (s : SvmState)
    (b : Option (UInt64 → UInt8)) :
    sysMemcpy.loop dst src len i (setBaseState s b) = setBaseState (sysMemcpy.loop dst src len i s) b := by
  induction i generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [sysMemcpy.loop, readU8_setBaseState, writeU8_setBaseState]
    exact ih _

private def mapStepBase {α : Type} (b : Option (UInt64 → UInt8)) : SvmStep α → SvmStep α
  | .ok v s => .ok v (setBaseState s b)
  | .err e s => .err e (setBaseState s b)

private theorem mapStepBase_unit {step : SvmStep Unit} {b : Option (UInt64 → UInt8)}
    {rv : UInt64} {mem' : UInt64 → UInt8} {md' : SvmMeta}
    (hEq : (match step with | .ok () s' => some (0, s'.mem, s'.toMeta) | .err _ _ => none) =
      some (rv, mem', md')) :
    (match mapStepBase b step with | .ok () s' => some (0, s'.mem, s'.toMeta) | .err _ _ => none) =
      some (rv, mem', setBase md' b) := by
  cases step with
  | ok u s' =>
    cases u
    cases hEq
    rfl
  | err _ _ => cases hEq

private theorem mapStepBase_u64 {step : SvmStep UInt64} {b : Option (UInt64 → UInt8)}
    {rv : UInt64} {mem' : UInt64 → UInt8} {md' : SvmMeta}
    (hEq : (match step with | .ok rc s' => some (rc, s'.mem, s'.toMeta) | .err _ _ => none) =
      some (rv, mem', md')) :
    (match mapStepBase b step with | .ok rc s' => some (rc, s'.mem, s'.toMeta) | .err _ _ => none) =
      some (rv, mem', setBase md' b) := by
  cases step with
  | ok rc s' =>
    cases hEq
    rfl
  | err _ _ => cases hEq

private theorem sysMemcpy_setBaseState (dst src len : UInt64) (s : SvmState) (b : Option (UInt64 → UInt8)) :
    sysMemcpy dst src len (setBaseState s b) = mapStepBase b (sysMemcpy dst src len s) := by
  unfold sysMemcpy
  split
  · rfl
  · split
    · rfl
    · simp only [sysMemcpy_loop_setBaseState, mapStepBase]

private theorem sysMemset_setBaseState (dst val len : UInt64) (s : SvmState) (b : Option (UInt64 → UInt8)) :
    sysMemset dst val len (setBaseState s b) = mapStepBase b (sysMemset dst val len s) := by
  unfold sysMemset
  split <;> rfl

private theorem sysMemcmp_setBaseState (a c len rp : UInt64) (s : SvmState) (b : Option (UInt64 → UInt8)) :
    sysMemcmp a c len rp (setBaseState s b) = mapStepBase b (sysMemcmp a c len rp s) := by
  unfold sysMemcmp
  split
  · rfl
  · simp only [memcmpLoop_setBaseState, writeU32_setBaseState, mapStepBase]

private theorem sysSha256_setBaseState (vp vl rp : UInt64) (s : SvmState) (b : Option (UInt64 → UInt8)) :
    sysSha256 vp vl rp (setBaseState s b) = mapStepBase b (sysSha256 vp vl rp s) := by
  unfold sysSha256
  split
  · rfl
  · simp only [readSliceVec_setBaseState, writeBytes_setBaseState, mapStepBase]

private theorem sysKeccak256_setBaseState (vp vl rp : UInt64) (s : SvmState) (b : Option (UInt64 → UInt8)) :
    sysKeccak256 vp vl rp (setBaseState s b) = mapStepBase b (sysKeccak256 vp vl rp s) := by
  unfold sysKeccak256
  split
  · rfl
  · simp only [readSliceVec_setBaseState, writeBytes_setBaseState, mapStepBase]

private theorem sysBlake3_setBaseState (vp vl rp : UInt64) (s : SvmState) (b : Option (UInt64 → UInt8)) :
    sysBlake3 vp vl rp (setBaseState s b) = mapStepBase b (sysBlake3 vp vl rp s) := by
  unfold sysBlake3
  split
  · rfl
  · simp only [readSliceVec_setBaseState, writeBytes_setBaseState, mapStepBase]

private theorem sysSecp256k1Recover_setBaseState (hp rid sp rp : UInt64) (s : SvmState) (b : Option (UInt64 → UInt8)) :
    sysSecp256k1Recover hp rid sp rp (setBaseState s b) = mapStepBase b (sysSecp256k1Recover hp rid sp rp s) := by
  unfold sysSecp256k1Recover
  split
  · rfl
  · split
    · rfl
    · dsimp only
      rw [readBytes_setBaseState, readBytes_setBaseState]
      change (match s.secp256k1RecoverHandler _ _ _ with
        | Except.ok pk =>
          if (pk.size == 64) = true then SvmStep.ok 0 ((setBaseState s b).writeBytes rp pk.data.toList)
          else SvmStep.ok 3 (setBaseState s b)
        | Except.error code =>
          if (code == 1 || code == 2 || code == 3) = true then SvmStep.ok code (setBaseState s b)
          else SvmStep.ok 3 (setBaseState s b)) = _
      cases s.secp256k1RecoverHandler (ByteArray.mk (s.readBytes hp 32).toArray) rid
          (ByteArray.mk (s.readBytes sp 64).toArray) with
      | ok pk =>
        dsimp only
        split <;> simp only [writeBytes_setBaseState, mapStepBase]
      | error code =>
        dsimp only
        split <;> rfl

private theorem sysGetClock_setBaseState (p : UInt64) (s : SvmState) (b : Option (UInt64 → UInt8)) :
    sysGetClock p (setBaseState s b) = mapStepBase b (sysGetClock p s) := by
  unfold sysGetClock
  split
  · rfl
  · split
    · rfl
    · simp only [writeU64_setBaseState, mapStepBase]; rfl

private theorem sysGetRent_setBaseState (p : UInt64) (s : SvmState) (b : Option (UInt64 → UInt8)) :
    sysGetRent p (setBaseState s b) = mapStepBase b (sysGetRent p s) := by
  unfold sysGetRent
  split
  · rfl
  · split
    · rfl
    · simp only [writeBytes_setBaseState, mapStepBase]; rfl

private theorem sysSetReturnData_setBaseState (bp len : UInt64) (s : SvmState) (b : Option (UInt64 → UInt8)) :
    sysSetReturnData bp len (setBaseState s b) = mapStepBase b (sysSetReturnData bp len s) := by
  unfold sysSetReturnData
  split
  · rfl
  · simp only [readBytes_setBaseState, mapStepBase]; rfl

private theorem sysGetReturnData_setBaseState (dp len pp : UInt64) (s : SvmState) (b : Option (UInt64 → UInt8)) :
    sysGetReturnData dp len pp (setBaseState s b) = mapStepBase b (sysGetReturnData dp len pp s) := by
  unfold sysGetReturnData
  dsimp only
  have hRd : (setBaseState s b).returnData = s.returnData := rfl
  have hPid : (setBaseState s b).returnDataProgramId = s.returnDataProgramId := rfl
  rw [hRd, hPid]
  split
  · rfl
  · split
    · rfl
    · simp only [writeBytes_setBaseState, mapStepBase]

private theorem sysCreateProgramAddress_setBaseState (sp sl pp ap : UInt64) (s : SvmState) (b : Option (UInt64 → UInt8)) :
    sysCreateProgramAddress sp sl pp ap (setBaseState s b) = mapStepBase b (sysCreateProgramAddress sp sl pp ap s) := by
  unfold sysCreateProgramAddress
  split
  · rfl
  · split
    · rfl
    · rw [mem_setBaseState]
      cases decodeSignerSeedGroup s.mem sp sl.toNat with
      | none => rfl
      | some seeds =>
        dsimp only
        rw [readBytes_setBaseState]
        split
        · split
          · rfl
          · simp only [writeBytes_setBaseState, mapStepBase]
        · rfl

private theorem applyPdaResult_setBaseState (ap bp : UInt64) (s : SvmState)
    (res : Option (List UInt8 × UInt8)) (b : Option (UInt64 → UInt8)) :
    applyPdaResult ap bp (setBaseState s b) res = mapStepBase b (applyPdaResult ap bp s res) := by
  cases res with
  | none => rfl
  | some p =>
    rcases p with ⟨digest, bump⟩
    unfold applyPdaResult
    dsimp only
    split
    · rfl
    · simp only [writeBytes_setBaseState, writeU8_setBaseState, mapStepBase]

private theorem sysTryFindProgramAddress_setBaseState (sp sl pp ap bp : UInt64) (s : SvmState)
    (b : Option (UInt64 → UInt8)) :
    sysTryFindProgramAddress sp sl pp ap bp (setBaseState s b) =
      mapStepBase b (sysTryFindProgramAddress sp sl pp ap bp s) := by
  unfold sysTryFindProgramAddress
  split
  · rfl
  · rw [mem_setBaseState]
    cases decodeSignerSeedGroup s.mem sp sl.toNat with
    | none => rfl
    | some seeds =>
      dsimp only
      split
      · rfl
      · unfold tryFindPdaDecoded
        dsimp only
        rw [readBytes_setBaseState]
        exact applyPdaResult_setBaseState ap bp s _ b

/-- Every non-CPI syscall in `solanaSyscallSem` neither reads nor modifies `cpiBaselineMem`. -/
private theorem solanaSyscallSem_setBase_ne_cpi
    {sym : String} (hNe : sym ≠ "sol_invoke_signed_c")
    (args : UInt64 × UInt64 × UInt64 × UInt64 × UInt64)
    (mem : UInt64 → UInt8) (md : SvmMeta) (b : Option (UInt64 → UInt8))
    {rv : UInt64} {mem' : UInt64 → UInt8} {md' : SvmMeta}
    (hCall : solanaSyscallSem.call sym args mem md = some (rv, mem', md')) :
    solanaSyscallSem.call sym args mem (setBase md b) = some (rv, mem', setBase md' b) := by
  unfold solanaSyscallSem at hCall ⊢
  dsimp only at hCall ⊢
  rw [ofMemMeta_setBase]
  split at hCall
  · simp only [sysLog, setBaseState] at hCall ⊢; cases hCall; rfl
  · simp only [sysLog64, setBaseState] at hCall ⊢; cases hCall; rfl
  · simp only [sysLogComputeUnits, setBaseState] at hCall ⊢; cases hCall; rfl
  · rw [sysMemcpy_setBaseState]; exact mapStepBase_unit hCall
  · rw [sysMemset_setBaseState]; exact mapStepBase_unit hCall
  · rw [sysMemcmp_setBaseState]; exact mapStepBase_unit hCall
  · rw [sysSha256_setBaseState]; exact mapStepBase_u64 hCall
  · rw [sysKeccak256_setBaseState]; exact mapStepBase_u64 hCall
  · rw [sysBlake3_setBaseState]; exact mapStepBase_u64 hCall
  · rw [sysSecp256k1Recover_setBaseState]; exact mapStepBase_u64 hCall
  · rw [sysGetClock_setBaseState]; exact mapStepBase_u64 hCall
  · rw [sysGetRent_setBaseState]; exact mapStepBase_u64 hCall
  · rw [sysSetReturnData_setBaseState]; exact mapStepBase_unit hCall
  · rw [sysGetReturnData_setBaseState]; exact mapStepBase_u64 hCall
  · rw [sysCreateProgramAddress_setBaseState]; exact mapStepBase_u64 hCall
  · rw [sysTryFindProgramAddress_setBaseState]; exact mapStepBase_u64 hCall
  · exact absurd rfl hNe
  · cases hCall

/-- Helper coverage predicate: every helper in `p.helpers` has a matching certificate in `hs`. -/
private def HelpersCovered (p : Program) (hs : List FuncCert) : Prop :=
  ∀ hf ∈ p.helpers.toList, ∃ hc ∈ hs, hc.func.name = hf.name

private theorem helpersCovered_of_machineReplay (mr : MachineReplay) :
    HelpersCovered mr.prog (mr.helperReplays.map (·.fc)) := by
  intro hf hMem
  rw [← mr.hHelpersFunc] at hMem
  obtain ⟨hr, hHrMem, hFunc⟩ := List.mem_map.mp hMem
  exact ⟨hr.fc, List.mem_map.mpr ⟨hr, hHrMem, rfl⟩, hFunc ▸ hr.hName⟩

/-- Reaching *any* `sol_invoke_signed_c` with `cpiBaselineMem = b`. -/
private def ReachesCpiWithBase (p : Program) (ec : FuncCert) (hs : List FuncCert)
    (x' : Input) (b : Option (UInt64 → UInt8)) : Prop :=
  ∃ f fc d saved dst args ss ir env,
    Reach p ec hs x' f fc d saved (.stmts (.syscall dst "sol_invoke_signed_c" args :: ss)) ir env ∧
    env.cpiBaselineMem = b

/-- Mutual simulation of `evalIRProgStmts` and `evalIRProgBlocks` under replacing
    `cpiBaselineMem` with `b`: either an inner `sol_invoke_signed_c` is reached first
    with `cpiBaselineMem = b`, or the entire evaluation replays with `setBase _ b`. -/
private theorem evalIRProg_setBase_or_cpi
    {p : Program} {ec : FuncCert} {hs : List FuncCert} (hCov : HelpersCovered p hs)
    (x' : Input) (b : Option (UInt64 → UInt8)) :
    ∀ fuel,
      (∀ f fc d saved ss ir env ir' env',
        Reach p ec hs x' f fc d saved (.stmts ss) ir (setBase env b) →
        evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss ir env = some (ir', env') →
        ReachesCpiWithBase p ec hs x' b ∨
          evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem fuel ss ir (setBase env b) =
            some (ir', setBase env' b)) ∧
      (∀ f fc d saved bid ir env rv mem' env',
        Reach p ec hs x' f fc d saved (.block bid) ir (setBase env b) →
        evalIRProgBlocks p solanaSyscallSem f fuel bid ir env = .halted rv mem' env' →
        ReachesCpiWithBase p ec hs x' b ∨
          evalIRProgBlocks p solanaSyscallSem f fuel bid ir (setBase env b) =
            .halted rv mem' (setBase env' b)) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro f fc d saved ss
      induction ss with
      | nil =>
        intro ir env ir' env' _ hEq
        simp only [evalIRProgBlocks.evalIRProgStmts, Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        exact Or.inr (by simp [evalIRProgBlocks.evalIRProgStmts])
      | cons s rest ihS =>
        intro ir env ir' env' hR hEq
        cases s with
        | syscall dst sym args =>
          by_cases hCpi : sym = "sol_invoke_signed_c"
          · subst hCpi
            exact Or.inl ⟨f, fc, d, saved, dst, args, rest, ir, setBase env b, hR, rfl⟩
          · unfold evalIRProgBlocks.evalIRProgStmts at hEq ⊢
            cases hCall : solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env with
            | none => simp [hCall] at hEq
            | some res =>
              rcases res with ⟨rv, mem1, env1⟩
              simp only [hCall] at hEq
              have hCall' := solanaSyscallSem_setBase_ne_cpi hCpi _ _ _ b hCall
              simp only [hCall']
              exact ihS _ _ _ _ (Reach.syscall hR hCall') hEq
        | call dst fnLabel args =>
          unfold evalIRProgBlocks.evalIRProgStmts at hEq
          cases hF : findHelper? p.helpers.toList fnLabel with
          | none => simp [hF] at hEq
          | some hf =>
            simp only [hF] at hEq
            split at hEq
            · simp [evalIRProgBlocks] at hEq
            · cases hEq
        | _ =>
          unfold evalIRProgBlocks.evalIRProgStmts at hEq ⊢
          cases hEv : evalIRStmt _ ir with
          | none => simp [hEv] at hEq
          | some ir1 =>
            simp only [hEv] at hEq
            exact ihS _ _ _ _ (Reach.plain hR hEv) hEq
    · intro _ _ _ _ _ _ _ _ _ _ _ hEq
      simp [evalIRProgBlocks] at hEq
  | succ k ih =>
    rcases ih with ⟨ihStmts, ihBlocks⟩
    have hStmtsSucc :
        ∀ f fc d saved ss ir env ir' env',
          Reach p ec hs x' f fc d saved (.stmts ss) ir (setBase env b) →
          evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem (k + 1) ss ir env = some (ir', env') →
          ReachesCpiWithBase p ec hs x' b ∨
            evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem (k + 1) ss ir (setBase env b) =
              some (ir', setBase env' b) := by
      intro f fc d saved ss
      induction ss with
      | nil =>
        intro ir env ir' env' _ hEq
        simp only [evalIRProgBlocks.evalIRProgStmts, Option.some.injEq, Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        exact Or.inr (by simp [evalIRProgBlocks.evalIRProgStmts])
      | cons s rest ihS =>
        intro ir env ir' env' hR hEq
        cases s with
        | syscall dst sym args =>
          by_cases hCpi : sym = "sol_invoke_signed_c"
          · subst hCpi
            exact Or.inl ⟨f, fc, d, saved, dst, args, rest, ir, setBase env b, hR, rfl⟩
          · unfold evalIRProgBlocks.evalIRProgStmts at hEq ⊢
            cases hCall : solanaSyscallSem.call sym (evalCallArgs ir args) ir.mem env with
            | none => simp [hCall] at hEq
            | some res =>
              rcases res with ⟨rv, mem1, env1⟩
              simp only [hCall] at hEq
              have hCall' := solanaSyscallSem_setBase_ne_cpi hCpi _ _ _ b hCall
              simp only [hCall']
              exact ihS _ _ _ _ (Reach.syscall hR hCall') hEq
        | call dst fnLabel args =>
          unfold evalIRProgBlocks.evalIRProgStmts at hEq ⊢
          cases hF : findHelper? p.helpers.toList fnLabel with
          | none => simp [hF] at hEq
          | some hf =>
            simp only [hF] at hEq ⊢
            cases hSz : (args.size == hf.params.size) with
            | false => simp [hSz] at hEq
            | true =>
              simp only [hSz, ↓reduceIte] at hEq ⊢
              have hSzEq : args.size = hf.params.size := beq_iff_eq.mp hSz
              have hHfMem : hf ∈ p.helpers.toList := List.mem_of_find?_eq_some hF
              obtain ⟨hc, hHcMem, hHcName⟩ := hCov hf hHfMem
              have hCalleeR := Reach.callee hR hF hSzEq hHcMem hHcName
              cases hBl : evalIRProgBlocks p solanaSyscallSem hf (k + 1) 0
                  (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
                    ir.rodataBase ir.rodataBytes) env with
              | stuck => simp [hBl] at hEq
              | halted rv mem1 env1 =>
                simp only [hBl] at hEq
                unfold evalIRProgBlocks at hBl
                cases hBlk0 : findBlock? hf.blocks.toList 0 with
                | none => simp [hBlk0] at hBl
                | some blk0 =>
                  simp only [hBlk0] at hBl
                  cases hS0 : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem k blk0.stmts.toList
                      (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
                        ir.rodataBase ir.rodataBytes) env with
                  | none => simp [hS0] at hBl
                  | some st1 =>
                    rcases st1 with ⟨ir1, envMid⟩
                    simp only [hS0] at hBl
                    have hBodyR := Reach.body hCalleeR hBlk0
                    rcases ihStmts _ _ _ _ _ _ _ _ _ hBodyR hS0 with hHit | hS0'
                    · exact Or.inl hHit
                    · cases hTerm : evalIRTerm blk0.term ir1 with
                      | ret v =>
                        simp only [hTerm] at hBl
                        cases hBl
                        have hBl' : evalIRProgBlocks p solanaSyscallSem hf (k + 1) 0
                            (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
                              ir.rodataBase ir.rodataBytes) (setBase env b) =
                            .halted rv ir1.mem (setBase env1 b) := by
                          unfold evalIRProgBlocks
                          simp only [hBlk0, hS0', hTerm]
                        simp only [hBl']
                        exact ihS _ _ _ _ (Reach.resume hR hF hSzEq hBl') hEq
                      | trap => simp [hTerm] at hBl
                      | jump tgt jargs =>
                        simp only [hTerm] at hBl
                        cases hTb : findBlock? hf.blocks.toList tgt with
                        | none => simp [hTb] at hBl
                        | some tb =>
                          simp only [hTb] at hBl
                          cases hJSz : (jargs.size == tb.params.size) with
                          | false => simp [hJSz] at hBl
                          | true =>
                            simp only [hJSz, ↓reduceIte] at hBl
                            have hJumpR := Reach.jump hCalleeR hBlk0 hS0' hTerm hTb (beq_iff_eq.mp hJSz)
                            rcases ihBlocks _ _ _ _ _ _ _ _ _ _ hJumpR hBl with hHit | hBlTail'
                            · exact Or.inl hHit
                            · have hBl' : evalIRProgBlocks p solanaSyscallSem hf (k + 1) 0
                                  (initFuncIRState hf (args.toList.map ir.vregs) ir.mem (ir.stackPtr + 4096)
                                    ir.rodataBase ir.rodataBytes) (setBase env b) =
                                  .halted rv mem1 (setBase env1 b) := by
                                unfold evalIRProgBlocks
                                simp only [hBlk0, hS0', hTerm, hTb, hJSz, ↓reduceIte]
                                exact hBlTail'
                              simp only [hBl']
                              exact ihS _ _ _ _ (Reach.resume hR hF hSzEq hBl') hEq
        | _ =>
          unfold evalIRProgBlocks.evalIRProgStmts at hEq ⊢
          cases hEv : evalIRStmt _ ir with
          | none => simp [hEv] at hEq
          | some ir1 =>
            simp only [hEv] at hEq
            exact ihS _ _ _ _ (Reach.plain hR hEv) hEq
    refine ⟨hStmtsSucc, ?_⟩
    intro f fc d saved bid ir env rv mem' env' hR hEq
    unfold evalIRProgBlocks at hEq ⊢
    cases hBlk : findBlock? f.blocks.toList bid with
    | none => simp [hBlk] at hEq
    | some blk =>
      simp only [hBlk] at hEq ⊢
      cases hS : evalIRProgBlocks.evalIRProgStmts p solanaSyscallSem k blk.stmts.toList ir env with
      | none => simp [hS] at hEq
      | some st1 =>
        rcases st1 with ⟨ir1, env1⟩
        simp only [hS] at hEq
        rcases ihStmts _ _ _ _ _ _ _ _ _ (Reach.body hR hBlk) hS with hHit | hS'
        · exact Or.inl hHit
        · simp only [hS']
          cases hTerm : evalIRTerm blk.term ir1 with
          | ret v =>
            simp only [hTerm] at hEq ⊢
            cases hEq
            exact Or.inr rfl
          | trap => simp [hTerm] at hEq
          | jump tgt jargs =>
            simp only [hTerm] at hEq ⊢
            cases hTb : findBlock? f.blocks.toList tgt with
            | none => simp [hTb] at hEq
            | some tb =>
              simp only [hTb] at hEq ⊢
              cases hJSz : (jargs.size == tb.params.size) with
              | false => simp [hJSz] at hEq
              | true =>
                simp only [hJSz, ↓reduceIte] at hEq ⊢
                exact ihBlocks _ _ _ _ _ _ _ _ _ _
                  (Reach.jump hR hBlk hS' hTerm hTb (beq_iff_eq.mp hJSz)) hEq

/-- Every `Reach` derivation replays under modifying `x.hostState.cpiBaselineMem := b`,
    or reaches an earlier `sol_invoke_signed_c` with `env.cpiBaselineMem = b`. -/
private theorem reach_setBase_or_cpi
    {p : Program} {ec : FuncCert} {hs : List FuncCert} (hCov : HelpersCovered p hs)
    {x : Input} (b : Option (UInt64 → UInt8))
    {f fc d saved loc ir env}
    (hr : Reach p ec hs x f fc d saved loc ir env) :
    let x' : Input := { x with hostState := setBase x.hostState b }
    ReachesCpiWithBase p ec hs x' b ∨ Reach p ec hs x' f fc d saved loc ir (setBase env b) := by
  intro x'
  induction hr with
  | entry => exact Or.inr Reach.entry
  | body _ hb ih =>
    rcases ih with hHit | hR
    · exact Or.inl hHit
    · exact Or.inr (Reach.body hR hb)
  | plain _ he ih =>
    rcases ih with hHit | hR
    · exact Or.inl hHit
    · exact Or.inr (Reach.plain hR he)
  | @syscall f fc d saved dst sym args ss ir env rv mem' env' _ hCall ih =>
    rcases ih with hHit | hR
    · exact Or.inl hHit
    · by_cases hCpi : sym = "sol_invoke_signed_c"
      · subst hCpi
        exact Or.inl ⟨f, fc, d, saved, dst, args, ss, ir, setBase env b, hR, rfl⟩
      · exact Or.inr (Reach.syscall hR (solanaSyscallSem_setBase_ne_cpi hCpi _ _ _ b hCall))
  | callee _ hFind hSz hMem hName ih =>
    rcases ih with hHit | hR
    · exact Or.inl hHit
    · exact Or.inr (Reach.callee hR hFind hSz hMem hName)
  | @resume f fc d saved dst name args ss ir env hf fuel rv mem' env' _ hFind hSz hEval ih =>
    rcases ih with hHit | hR
    · exact Or.inl hHit
    · have hHfMem : hf ∈ p.helpers.toList := List.mem_of_find?_eq_some hFind
      obtain ⟨hc, hHcMem, hHcName⟩ := hCov hf hHfMem
      rcases (evalIRProg_setBase_or_cpi hCov x' b fuel).2 _ _ _ _ _ _ _ _ _ _
          (Reach.callee hR hFind hSz hHcMem hHcName) hEval with hHit | hEval'
      · exact Or.inl hHit
      · exact Or.inr (Reach.resume hR hFind hSz hEval')
  | @jump f fc d saved bid ir env blk fuel ir' env' tgt args tb _ hBlk hStmts hTerm hTb hSz ih =>
    rcases ih with hHit | hR
    · exact Or.inl hHit
    · rcases (evalIRProg_setBase_or_cpi hCov x' b fuel).1 _ _ _ _ _ _ _ _ _
          (Reach.body hR hBlk) hStmts with hHit | hStmts'
      · exact Or.inl hHit
      · exact Or.inr (Reach.jump hR hBlk hStmts' hTerm hTb hSz)

/-- **THEOREM 1a (CPI Uninhabitability of `FullCursorReplayCertificate`)**:
    No program that can reach `sol_invoke_signed_c` on *any* valid input `x`
    (even with `defaultCpiHandler`, 0 spills, 0 `.rodata`, valid `CursorRuntimeInput`)
    can inhabit `FullCursorReplayCertificate`. -/
theorem fullCursorReplay_uninhabited_of_reachable_cpi
    (c : FullCursorReplayCertificate) {x : Input}
    (hPriv : x.privateRegion = cursorSpillPriv c.cursorBundle.frame c.machineReplay x.initStackSp)
    (hResp : HostRespectsPrivate (cursorSpillPriv c.cursorBundle.frame c.machineReplay x.initStackSp)
      x.hostState.cpiHandler)
    {f fc d saved dst args ss ir env}
    (hr : Reach c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x f fc d saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: ss)) ir env) :
    False := by
  let b : Option (UInt64 → UInt8) := some (fun _ => 0)
  let x' : Input := { x with hostState := setBase x.hostState b }
  have hCov : HelpersCovered c.optReplay.optProg (c.machineReplay.helperReplays.map (·.fc)) :=
    c.hMachLink ▸ helpersCovered_of_machineReplay c.machineReplay
  have hHit : ReachesCpiWithBase c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x' b := by
    rcases reach_setBase_or_cpi hCov b hr with hEarly | hSame
    · exact hEarly
    · exact ⟨f, fc, d, saved, dst, args, ss, ir, setBase env b, hSame, rfl⟩
  rcases hHit with ⟨f', fc', d', saved', dst', args', ss', ir', env', hr', hBase⟩
  have hSafe := c.hostSafe x' hPriv hResp f' fc' d' saved' dst' "sol_invoke_signed_c" args' ss'
    ir' env' hr' ir'.mem (fun _ _ => rfl) ((reach_host_handlers hr').1 ▸ hResp)
  have hNone : env'.cpiBaselineMem = none := hSafe.baselineNone
  have hContra : some (fun _ : UInt64 => (0 : UInt8)) = none := hBase.symm.trans hNone
  cases hContra

/-- **COROLLARY 1a' (Directly over `CursorRuntimeInput`)**:
    Even when `x` satisfies the full `CursorRuntimeInput c x s` (including `RuntimeInputContract`,
    `x.initStackSp = sbpfInitStackSp`, `RodataMirror`, and `HostRespectsPrivate`),
    reaching `sol_invoke_signed_c` yields `False`. -/
theorem fullCursorReplay_uninhabited_of_cursorRuntimeInput_cpi
    (c : FullCursorReplayCertificate) {x : Input} {s : SvmState}
    (hIn : CursorRuntimeInput c x s)
    {f fc d saved dst args ss ir env}
    (hr : Reach c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x f fc d saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: ss)) ir env) :
    False :=
  fullCursorReplay_uninhabited_of_reachable_cpi c hIn.privEq hIn.cpiPriv hr

/-- **THEOREM 1b (CPI Uninhabitability of `FullReplayCertificate`)**:
    Identical contradiction for `FullReplayCertificate`. -/
theorem fullReplay_uninhabited_of_reachable_cpi
    (c : FullReplayCertificate) {x : Input}
    (hPriv : x.privateRegion = backendPrivate)
    (hResp : HostRespectsPrivate backendPrivate x.hostState.cpiHandler)
    {f fc d saved dst args ss ir env}
    (hr : Reach c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x f fc d saved
      (.stmts (.syscall dst "sol_invoke_signed_c" args :: ss)) ir env) :
    False := by
  let b : Option (UInt64 → UInt8) := some (fun _ => 0)
  let x' : Input := { x with hostState := setBase x.hostState b }
  have hCov : HelpersCovered c.optReplay.optProg (c.machineReplay.helperReplays.map (·.fc)) :=
    c.hMachLink ▸ helpersCovered_of_machineReplay c.machineReplay
  have hHit : ReachesCpiWithBase c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x' b := by
    rcases reach_setBase_or_cpi hCov b hr with hEarly | hSame
    · exact hEarly
    · exact ⟨f, fc, d, saved, dst, args, ss, ir, setBase env b, hSame, rfl⟩
  rcases hHit with ⟨f', fc', d', saved', dst', args', ss', ir', env', hr', hBase⟩
  have hSafe := c.hostSafe x' hPriv hResp f' fc' d' saved' dst' "sol_invoke_signed_c" args' ss'
    ir' env' hr' ir'.mem (fun _ _ => rfl) ((reach_host_handlers hr').1 ▸ hResp)
  have hNone : env'.cpiBaselineMem = none := hSafe.baselineNone
  have hContra : some (fun _ : UInt64 => (0 : UInt8)) = none := hBase.symm.trans hNone
  cases hContra

/-! ## 2. `.rodata` + Memory-Writing Syscall Uninhabitability (`syscallPreservesRodata`) -/

private theorem u8_add_one_ne (x : UInt8) : x + 1 ≠ x := by
  intro h
  have hNat := congrArg UInt8.toNat h
  change (x.toNat + 1) % 256 = x.toNat at hNat
  have hLt : x.toNat < 256 := x.toBitVec.isLt
  omega

private theorem u8_toUInt64_toUInt8 (x : UInt8) : x.toUInt64.toUInt8 = x := by
  apply UInt8.toNat_inj.mp
  have h1 : x.toUInt64.toNat = x.toNat := by
    rw [UInt8.toNat_toUInt64]
  have h2 : x.toUInt64.toUInt8.toNat = x.toUInt64.toNat % 256 := by
    rw [UInt64.toNat_toUInt8]
  have hLt : x.toNat < 256 := x.toBitVec.isLt
  rw [h2, h1, Nat.mod_eq_of_lt hLt]

private theorem rodataMirror_mem0 (ro : ByteArray)
    (hRoBound : (8 : UInt64).toNat + ro.size ≤ STACK_MEM_LO.toNat) :
    RodataMirror (fun a => rodataByte ro (a - 8).toNat) 8 ro := by
  intro k hk
  change rodataByte ro ((8 + UInt64.ofNat k) - 8).toNat = rodataByte ro k
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hStk : STACK_MEM_LO.toNat < 2 ^ 64 := STACK_MEM_LO.toBitVec.isLt
  have hKlt : k < 2 ^ 64 := by omega
  have hSub : ((8 : UInt64) + UInt64.ofNat k) - 8 = UInt64.ofNat k := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat', h8]
    have hMod : (8 + k % 2 ^ 64) % 2 ^ 64 = 8 + k := by
      rw [Nat.mod_eq_of_lt hKlt, Nat.mod_eq_of_lt (by omega)]
    rw [hMod, Nat.mod_eq_of_lt hKlt]
    omega
  rw [hSub, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hKlt]

/-- **THEOREM 2a (`.rodata` + `sol_get_clock_sysvar` Uninhabitability)**:
    No `FullCursorReplayCertificate` can have non-empty `.rodata` (fitting under `STACK_MEM_LO`)
    and contain a syntactic `sol_get_clock_sysvar` anywhere in `entry :: helpers`. -/
theorem fullCursorReplay_uninhabited_of_rodata_and_clock
    (c : FullCursorReplayCertificate)
    (hRoPos : 0 < c.optReplay.optProg.rodata.size)
    (hRoBound : (8 : UInt64).toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    {f b dst args}
    (hf : f ∈ c.optReplay.optProg.entry :: c.optReplay.optProg.helpers.toList)
    (hb : b ∈ f.blocks.toList)
    (hs : Stmt.syscall dst "sol_get_clock_sysvar" args ∈ b.stmts.toList) :
    False := by
  let ro := c.optReplay.optProg.rodata
  let badByte : UInt8 := rodataByte ro 0 + 1
  let mem0 : UInt64 → UInt8 := fun a => rodataByte ro (a - 8).toNat
  let md0 : SvmMeta := { slot := badByte.toUInt64 }
  have hMir0 : RodataMirror mem0 8 ro := rodataMirror_mem0 ro hRoBound
  have hPres := c.syscallPreservesRodata 8 hRoBound f hf b hb dst "sol_get_clock_sysvar" args hs
    (8, 0, 0, 0, 0) mem0 md0
  let s5 := (((((SvmState.ofMemMeta mem0 md0).writeU64 8 md0.slot).writeU64 (8 + 8)
    md0.epochStartTimestamp).writeU64 (8 + 16) md0.epoch).writeU64 (8 + 24)
    md0.leaderScheduleEpoch).writeU64 (8 + 32) md0.unixTimestamp
  have hCall : solanaSyscallSem.call "sol_get_clock_sysvar" (8, 0, 0, 0, 0) mem0 md0 =
      some (0, s5.mem, s5.toMeta) := by
    simp only [solanaSyscallSem, sysGetClock]
    rfl
  have hMir1 : RodataMirror s5.mem 8 ro := hPres 0 s5.mem s5.toMeta hCall hMir0
  have hAt8 := hMir1 0 hRoPos
  have hRead8 : s5.mem (8 + UInt64.ofNat 0) = badByte := by
    have h8eq : (8 : UInt64) + UInt64.ofNat 0 = 8 := rfl
    rw [h8eq]
    have hOut : ∀ (k : UInt64) (v : UInt64) (st : SvmState),
        k.toNat ≥ 16 → k.toNat ≤ 40 → (st.writeU64 k v).mem 8 = st.mem 8 := by
      intro k v st hkLo hkHi
      exact SvmState.mem_writeU64_outside st k 8 v
        (UInt64.le_iff_toNat_le.mpr (by have : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 2 ^ 64 - 9 := rfl; omega))
        (Or.inl (UInt64.lt_iff_toNat_lt.mpr (by change 8 < k.toNat; omega)))
    dsimp only [s5]
    rw [hOut (8 + 32) _ _ (by decide) (by decide),
        hOut (8 + 24) _ _ (by decide) (by decide),
        hOut (8 + 16) _ _ (by decide) (by decide),
        hOut (8 + 8) _ _ (by decide) (by decide)]
    have hLoByte : ((((SvmState.ofMemMeta mem0 md0).writeU64 8 badByte.toUInt64).mem 8)) =
        badByte.toUInt64.toUInt8 := by
      simp [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8]
    exact hLoByte.trans (u8_toUInt64_toUInt8 badByte)
  rw [hRead8] at hAt8
  exact u8_add_one_ne (rodataByte ro 0) hAt8

/-- **THEOREM 2b (`.rodata` + `sol_memset_` Uninhabitability)**:
    Same contradiction for any `FullCursorReplayCertificate` with non-empty `.rodata`
    containing `sol_memset_`. -/
theorem fullCursorReplay_uninhabited_of_rodata_and_memset
    (c : FullCursorReplayCertificate)
    (hRoPos : 0 < c.optReplay.optProg.rodata.size)
    (hRoBound : (8 : UInt64).toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    {f b dst args}
    (hf : f ∈ c.optReplay.optProg.entry :: c.optReplay.optProg.helpers.toList)
    (hb : b ∈ f.blocks.toList)
    (hs : Stmt.syscall dst "sol_memset_" args ∈ b.stmts.toList) :
    False := by
  let ro := c.optReplay.optProg.rodata
  let badByte : UInt8 := rodataByte ro 0 + 1
  let mem0 : UInt64 → UInt8 := fun a => rodataByte ro (a - 8).toNat
  let md0 : SvmMeta := {}
  have hMir0 : RodataMirror mem0 8 ro := rodataMirror_mem0 ro hRoBound
  have hPres := c.syscallPreservesRodata 8 hRoBound f hf b hb dst "sol_memset_" args hs
    (8, badByte.toUInt64, 1, 0, 0) mem0 md0
  have hCall : solanaSyscallSem.call "sol_memset_" (8, badByte.toUInt64, 1, 0, 0) mem0 md0 =
      some (0, memFillBytes mem0 8 badByte.toUInt64.toUInt8 1, md0) := by
    simp only [solanaSyscallSem, sysMemset]
    rfl
  have hMir1 := hPres 0 _ md0 hCall hMir0
  have hAt8 := hMir1 0 hRoPos
  have hEval8 : memFillBytes mem0 8 badByte.toUInt64.toUInt8 1 (8 + UInt64.ofNat 0) = badByte := by
    change (if ((8 : UInt64) - 8).toNat < 1 then badByte.toUInt64.toUInt8 else mem0 8) = badByte
    have h0 : ((8 : UInt64) - 8).toNat = 0 := rfl
    rw [h0]
    simp only [show (0 : Nat) < 1 from by decide, ↓reduceIte]
    exact u8_toUInt64_toUInt8 badByte
  rw [hEval8] at hAt8
  exact u8_add_one_ne (rodataByte ro 0) hAt8

/-! ## 3. Unsupported-Syscall Uninhabitability (`SyscallArgsSafe` fallback `| _ => False`) -/

/-- **THEOREM 3a**: Any `FullCursorReplayCertificate` whose program reaches any of the 9
    `ExecutionContract.supportedHostSyscalls` missing from `SyscallArgsSafe`
    (`sol_memcpy_`, `sol_memcmp_`, `sol_get_rent_sysvar`, `sol_create_program_address`,
    `sol_keccak256`, `sol_blake3`, `sol_secp256k1_recover`, `sol_log_`,
    `sol_log_compute_units_`) yields `False`. -/
theorem fullCursorReplay_uninhabited_of_unsupported_syscall
    (c : FullCursorReplayCertificate) {x : Input}
    (hPriv : x.privateRegion = cursorSpillPriv c.cursorBundle.frame c.machineReplay x.initStackSp)
    (hResp : HostRespectsPrivate (cursorSpillPriv c.cursorBundle.frame c.machineReplay x.initStackSp)
      x.hostState.cpiHandler)
    {f fc d saved dst sym args ss ir env}
    (hr : Reach c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x f fc d saved
      (.stmts (.syscall dst sym args :: ss)) ir env)
    (hUnsupported : sym ≠ "sol_log_64_" ∧ sym ≠ "sol_memset_" ∧ sym ≠ "sol_get_clock_sysvar" ∧
      sym ≠ "sol_sha256" ∧ sym ≠ "sol_try_find_program_address" ∧ sym ≠ "sol_set_return_data" ∧
      sym ≠ "sol_get_return_data" ∧ sym ≠ "sol_invoke_signed_c") :
    False := by
  have hSafe := c.hostSafe x hPriv hResp f fc d saved dst sym args ss ir env hr
    ir.mem (fun _ _ => rfl) ((reach_host_handlers hr).1 ▸ hResp)
  unfold SyscallArgsSafe at hSafe
  split at hSafe
  · exact hUnsupported.1 rfl
  · exact hUnsupported.2.1 rfl
  · exact hUnsupported.2.2.1 rfl
  · exact hUnsupported.2.2.2.1 rfl
  · exact hUnsupported.2.2.2.2.1 rfl
  · exact hUnsupported.2.2.2.2.2.1 rfl
  · exact hUnsupported.2.2.2.2.2.2.1 rfl
  · exact hUnsupported.2.2.2.2.2.2.2 rfl
  · exact hSafe

/-- **THEOREM 3b**: Identical contradiction for `FullReplayCertificate`. -/
theorem fullReplay_uninhabited_of_unsupported_syscall
    (c : FullReplayCertificate) {x : Input}
    (hPriv : x.privateRegion = backendPrivate)
    (hResp : HostRespectsPrivate backendPrivate x.hostState.cpiHandler)
    {f fc d saved dst sym args ss ir env}
    (hr : Reach c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x f fc d saved
      (.stmts (.syscall dst sym args :: ss)) ir env)
    (hUnsupported : sym ≠ "sol_log_64_" ∧ sym ≠ "sol_memset_" ∧ sym ≠ "sol_get_clock_sysvar" ∧
      sym ≠ "sol_sha256" ∧ sym ≠ "sol_try_find_program_address" ∧ sym ≠ "sol_set_return_data" ∧
      sym ≠ "sol_get_return_data" ∧ sym ≠ "sol_invoke_signed_c") :
    False := by
  have hSafe := c.hostSafe x hPriv hResp f fc d saved dst sym args ss ir env hr
    ir.mem (fun _ _ => rfl) ((reach_host_handlers hr).1 ▸ hResp)
  unfold SyscallArgsSafe at hSafe
  split at hSafe
  · exact hUnsupported.1 rfl
  · exact hUnsupported.2.1 rfl
  · exact hUnsupported.2.2.1 rfl
  · exact hUnsupported.2.2.2.1 rfl
  · exact hUnsupported.2.2.2.2.1 rfl
  · exact hUnsupported.2.2.2.2.2.1 rfl
  · exact hUnsupported.2.2.2.2.2.2.1 rfl
  · exact hUnsupported.2.2.2.2.2.2.2 rfl
  · exact hSafe

/-! ## 4. Unconstrained `x.ptr` in `hostSafe` (Missing `RuntimeInputContract`) -/

/-- **THEOREM 4a**: Because `FullCursorReplayCertificate.hostSafe` quantifies over all
    `x : Input` without `RuntimeInputContract` (`x.ptr = ACC_MEM_LO`), any program with
    a non-empty `cursorSpillPriv` (e.g. ≥ 1 spill slot) whose entry block begins by
    calling `sol_memset_` on `x.ptr` with positive length is uninhabited: instantiate
    `x.ptr` directly inside `cursorSpillPriv`. -/
theorem fullCursorReplay_uninhabited_of_spill_and_ptr_memset
    (c : FullCursorReplayCertificate)
    {p : Ptr}
    (hSpill : cursorSpillPriv c.cursorBundle.frame c.machineReplay sbpfInitStackSp p)
    {b : Block}
    (hBlk0 : findBlock? c.optReplay.optProg.entry.blocks.toList 0 = some b)
    {dst rVal rLen ss} {n : UInt64}
    (hStmts : b.stmts.toList =
      .constImm rLen n :: .syscall dst "sol_memset_" #[c.entryParam, rVal, rLen] :: ss)
    (hNe : rLen ≠ c.entryParam) (hLenPos : 0 < n) :
    False := by
  let priv := cursorSpillPriv c.cursorBundle.frame c.machineReplay sbpfInitStackSp
  let x : Input :=
    { ptr := p
      initMem := fun _ => 0
      initStackSp := sbpfInitStackSp
      rodataBase := 0
      hostState := { cpiHandler := defaultCpiHandler }
      privateRegion := priv }
  let ir0 := initFuncIRState c.optReplay.optProg.entry [p] (fun _ => 0) sbpfInitStackSp 0
    c.optReplay.optProg.rodata
  let ir1 := ir0.setVReg rLen n
  have hBody : Reach c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x
      c.optReplay.optProg.entry c.machineReplay.entryReplay.fc 0 []
      (.stmts (.constImm rLen n :: .syscall dst "sol_memset_" #[c.entryParam, rVal, rLen] :: ss))
      ir0 x.hostState := by
    have hb := Reach.body (p := c.optReplay.optProg) (ec := c.machineReplay.entryReplay.fc)
      (hs := c.machineReplay.helperReplays.map (·.fc)) (x := x) Reach.entry hBlk0
    simpa [hStmts, x, ir0] using hb
  have hR : Reach c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x
      c.optReplay.optProg.entry c.machineReplay.entryReplay.fc 0 []
      (.stmts (.syscall dst "sol_memset_" #[c.entryParam, rVal, rLen] :: ss))
      ir1 x.hostState :=
    Reach.plain hBody rfl
  have hSafe := c.hostSafe x rfl (defaultCpiHandler_respects_private priv)
    _ _ _ _ _ "sol_memset_" _ _ _ _ hR ir1.mem (fun _ _ => rfl)
    (defaultCpiHandler_respects_private priv)
  have hNoWrite := hSafe p hSpill
  have hPtrVal : ir1.vregs c.entryParam = p := by
    simp [ir1, ir0, IRState.setVReg, initFuncIRState, c.hSpillEntryParams, bindParallelVals, hNe.symm]
  have hLenVal : ir1.vregs rLen = n := by
    simp [ir1, IRState.setVReg]
  have hArg1 : (evalCallArgs ir1 #[c.entryParam, rVal, rLen]).1 = p := by
    simp [evalCallArgs, hPtrVal]
  have hArg3 : (evalCallArgs ir1 #[c.entryParam, rVal, rLen]).2.2.1 = n := by
    simp [evalCallArgs, hLenVal]
  have hWrites : MemsetWrites
      (evalCallArgs ir1 #[c.entryParam, rVal, rLen]).1
      (evalCallArgs ir1 #[c.entryParam, rVal, rLen]).2.2.1 p := by
    rw [hArg1, hArg3]
    refine ⟨0, UInt64.lt_iff_toNat_lt.mp hLenPos, by simp⟩
  exact hNoWrite hWrites

/-- **THEOREM 4b**: In `FullReplayCertificate`, `backendPrivate` (`[STACK_MEM_LO, STACK_MEM_HI)`)
    is ALWAYS non-empty even with **0 register spills**! Picking `x.ptr := STACK_MEM_LO`
    falsifies `FullReplayCertificate.hostSafe` immediately for any `sol_memset_` on `x.ptr`. -/
theorem fullReplay_uninhabited_of_ptr_memset
    (c : FullReplayCertificate)
    {b : Block}
    (hBlk0 : findBlock? c.optReplay.optProg.entry.blocks.toList 0 = some b)
    {dst rVal rLen ss} {n : UInt64}
    (hStmts : b.stmts.toList =
      .constImm rLen n :: .syscall dst "sol_memset_" #[c.entryParam, rVal, rLen] :: ss)
    (hNe : rLen ≠ c.entryParam) (hLenPos : 0 < n) :
    False := by
  let x : Input :=
    { ptr := STACK_MEM_LO
      initMem := fun _ => 0
      initStackSp := sbpfInitStackSp
      rodataBase := 0
      hostState := { cpiHandler := defaultCpiHandler }
      privateRegion := backendPrivate }
  let ir0 := initFuncIRState c.optReplay.optProg.entry [STACK_MEM_LO] (fun _ => 0) sbpfInitStackSp 0
    c.optReplay.optProg.rodata
  let ir1 := ir0.setVReg rLen n
  have hPrivLo : backendPrivate STACK_MEM_LO := ⟨Nat.le_refl _, by decide⟩
  have hBody : Reach c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x
      c.optReplay.optProg.entry c.machineReplay.entryReplay.fc 0 []
      (.stmts (.constImm rLen n :: .syscall dst "sol_memset_" #[c.entryParam, rVal, rLen] :: ss))
      ir0 x.hostState := by
    have hb := Reach.body (p := c.optReplay.optProg) (ec := c.machineReplay.entryReplay.fc)
      (hs := c.machineReplay.helperReplays.map (·.fc)) (x := x) Reach.entry hBlk0
    simpa [hStmts, x, ir0] using hb
  have hR : Reach c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x
      c.optReplay.optProg.entry c.machineReplay.entryReplay.fc 0 []
      (.stmts (.syscall dst "sol_memset_" #[c.entryParam, rVal, rLen] :: ss))
      ir1 x.hostState :=
    Reach.plain hBody rfl
  have hSafe := c.hostSafe x rfl (defaultCpiHandler_respects_private backendPrivate)
    _ _ _ _ _ "sol_memset_" _ _ _ _ hR ir1.mem (fun _ _ => rfl)
    (defaultCpiHandler_respects_private backendPrivate)
  have hNoWrite := hSafe STACK_MEM_LO hPrivLo
  have hPtrVal : ir1.vregs c.entryParam = STACK_MEM_LO := by
    simp [ir1, ir0, IRState.setVReg, initFuncIRState, c.hSpillEntryParams, bindParallelVals, hNe.symm]
  have hLenVal : ir1.vregs rLen = n := by
    simp [ir1, IRState.setVReg]
  have hArg1 : (evalCallArgs ir1 #[c.entryParam, rVal, rLen]).1 = STACK_MEM_LO := by
    simp [evalCallArgs, hPtrVal]
  have hArg3 : (evalCallArgs ir1 #[c.entryParam, rVal, rLen]).2.2.1 = n := by
    simp [evalCallArgs, hLenVal]
  have hWrites : MemsetWrites
      (evalCallArgs ir1 #[c.entryParam, rVal, rLen]).1
      (evalCallArgs ir1 #[c.entryParam, rVal, rLen]).2.2.1 STACK_MEM_LO := by
    rw [hArg1, hArg3]
    refine ⟨0, UInt64.lt_iff_toNat_lt.mp hLenPos, by simp⟩
  exact hNoWrite hWrites

#print axioms fullCursorReplay_uninhabited_of_reachable_cpi
#print axioms fullCursorReplay_uninhabited_of_cursorRuntimeInput_cpi
#print axioms fullReplay_uninhabited_of_reachable_cpi
#print axioms fullCursorReplay_uninhabited_of_rodata_and_clock
#print axioms fullCursorReplay_uninhabited_of_rodata_and_memset
#print axioms fullCursorReplay_uninhabited_of_unsupported_syscall
#print axioms fullReplay_uninhabited_of_unsupported_syscall
#print axioms fullCursorReplay_uninhabited_of_spill_and_ptr_memset
#print axioms fullReplay_uninhabited_of_ptr_memset

end FullCursorReplayVacuityWitness

/-! ============ Part B ============ -/
namespace WitnessW1

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramBlockRefinement
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.ExecutionContract
open LeanSVM.Compiler.RuntimeFrameSafety LeanSVM.Compiler.SpillSafeProofs
open LeanSVM.Compiler.SpillTransfer LeanSVM.Compiler.SpillReachability
open LeanSVM.Compiler.StrictElfDischarge LeanSVM.Compiler.StrictElfDischargeCursor

/-! ## 1. Multi-Depth Helper Obstruction (`checkSpillProg` & `checkSpillProgFrame` = `false` ∀ `cert`) -/

/-- Minimal 2-helper DAG matching the exact shape of `fn_0_` (`[1, 2]`) and `fn_1_` (`[2, 3]`)
    present in all 11/11 `cursorScratch` Percolator ELFs:
    `entry` calls `hA` (depth 1) and `hB` (depth 1); `hA` also calls `hB` (depth 2). -/
def multiDepthProg : Program :=
  { entry :=
      { name := "entry", labelPrefix := "", isEntry := true, params := #[0],
        stackAllocBytes := 0, nextVReg := 3,
        blocks := #[{ id := 0, params := #[],
                      stmts := #[.call (some 1) "hA" #[0], .call (some 2) "hB" #[0]],
                      term := .ret 2 }] },
    helpers := #[
      { name := "hA", labelPrefix := "hA", isEntry := false, params := #[0],
        stackAllocBytes := 0, nextVReg := 2,
        blocks := #[{ id := 0, params := #[],
                      stmts := #[.call (some 1) "hB" #[0]],
                      term := .ret 1 }] },
      { name := "hB", labelPrefix := "hB", isEntry := false, params := #[0],
        stackAllocBytes := 0, nextVReg := 1,
        blocks := #[{ id := 0, params := #[], stmts := #[], term := .ret 0 }] }
    ],
    rodata := .empty }

private def callStep (cert : SpillProgCert) (sp : Int) (env : SpillEnv)
    (dst? : Option VReg) (lbl : String) (args : Array VReg) : Option SpillEnv :=
  match lookupKey cert.helpers lbl with
  | none => none
  | some hfc =>
    let postEnv := callPostEnv env dst? hfc.summary.calleeRetVal
    if decide (sp + 4096 = hfc.sp ∧ hfc.sp < 2 ^ 64) &&
        checkSpillCallSummary sp hfc.sp env postEnv dst? args hfc.summary then some postEnv else none

private theorem callStep_sp {cert sp env dst? lbl args env'}
    (h : callStep cert sp env dst? lbl args = some env') :
    ∃ hfc, lookupKey cert.helpers lbl = some hfc ∧ sp + 4096 = hfc.sp := by
  unfold callStep at h
  cases hLook : lookupKey cert.helpers lbl with
  | none => simp [hLook] at h
  | some hfc =>
    simp only [hLook] at h
    split at h
    · rename_i hCond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      exact ⟨hfc, rfl, hCond.1.1⟩
    · cases h

private theorem multiDepth_contradiction (cert : SpillProgCert)
    (hE : (match (lookupKey cert.entry.blocks 0).bind (fun e0 =>
            (callStep cert cert.entry.sp e0 (some 1) "hA" #[0]).bind (fun e1 =>
            (callStep cert cert.entry.sp e1 (some 2) "hB" #[0]).bind some)) with
          | none => false
          | some exitEnv => checkSpillTerm cert.entry multiDepthProg.entry.blocks exitEnv (.ret 2)) = true)
    (hA : (match lookupKey cert.helpers "hA" with
          | some hfcA =>
            decide (hfcA.summary.calleeParams = #[0]) &&
            (match lookupKey hfcA.blocks 0 with | some e => hfcA.summary.calleeEntry.le e | none => false) &&
            (match (lookupKey hfcA.blocks 0).bind (fun a0 =>
              (callStep cert hfcA.sp a0 (some 1) "hB" #[0]).bind some) with
            | none => false
            | some exitEnv => checkSpillTerm hfcA multiDepthProg.helpers[0].blocks exitEnv (.ret 1))
          | none => false) = true) :
    False := by
  cases hE0 : lookupKey cert.entry.blocks 0 with
  | none => simp [hE0] at hE
  | some e0 =>
    simp only [hE0, Option.bind_some] at hE
    cases hS1 : callStep cert cert.entry.sp e0 (some 1) "hA" #[0] with
    | none => simp [hS1] at hE
    | some e1 =>
      simp only [hS1, Option.bind_some] at hE
      cases hS2 : callStep cert cert.entry.sp e1 (some 2) "hB" #[0] with
      | none => simp [hS2] at hE
      | some e2 =>
        obtain ⟨hfcA, hLookA, hSpA⟩ := callStep_sp hS1
        obtain ⟨hfcB1, hLookB1, hSpB1⟩ := callStep_sp hS2
        simp only [hLookA, Bool.and_eq_true] at hA
        have hABlk := hA.2
        cases hA0 : lookupKey hfcA.blocks 0 with
        | none => simp [hA0] at hABlk
        | some a0 =>
          simp only [hA0, Option.bind_some] at hABlk
          cases hS3 : callStep cert hfcA.sp a0 (some 1) "hB" #[0] with
          | none => simp [hS3] at hABlk
          | some a1 =>
            obtain ⟨hfcB2, hLookB2, hSpB2⟩ := callStep_sp hS3
            have hEqB : hfcB1 = hfcB2 := Option.some.inj (hLookB1.symm.trans hLookB2)
            subst hEqB
            omega

/-- **Theorem 1a**: For `multiDepthProg` (any DAG with a helper called at depth 1 and depth 2),
    BOTH `checkSpillProg` and `checkSpillProgFrame` return `false` for EVERY `SpillProgCert`. -/
theorem multiDepth_no_spillCert :
    (∀ cert, checkSpillProg cert multiDepthProg = false) ∧
    (∀ fcert ec hs initSp cert, checkSpillProgFrame fcert ec hs initSp cert multiDepthProg = false) := by
  constructor
  · intro cert
    cases hT : checkSpillProg cert multiDepthProg with
    | false => rfl
    | true =>
      exfalso
      change (decide (cert.frameLo ≤ 0x300000000) &&
        (decide (cert.entry.summary.calleeParams = #[0]) &&
          (match lookupKey cert.entry.blocks 0 with | some e => cert.entry.summary.calleeEntry.le e | none => false) &&
          ((match (lookupKey cert.entry.blocks 0).bind (fun e0 =>
              (callStep cert cert.entry.sp e0 (some 1) "hA" #[0]).bind (fun e1 =>
              (callStep cert cert.entry.sp e1 (some 2) "hB" #[0]).bind some)) with
            | none => false
            | some exitEnv => checkSpillTerm cert.entry multiDepthProg.entry.blocks exitEnv (.ret 2)) && true)) &&
        ((match lookupKey cert.helpers "hA" with
          | some hfcA =>
            decide (hfcA.summary.calleeParams = #[0]) &&
            (match lookupKey hfcA.blocks 0 with | some e => hfcA.summary.calleeEntry.le e | none => false) &&
            ((match (lookupKey hfcA.blocks 0).bind (fun a0 =>
              (callStep cert hfcA.sp a0 (some 1) "hB" #[0]).bind some) with
            | none => false
            | some exitEnv => checkSpillTerm hfcA multiDepthProg.helpers[0].blocks exitEnv (.ret 1)) && true)
          | none => false) &&
         ((match lookupKey cert.helpers "hB" with | some hfcB => checkSpillFunc cert hfcB multiDepthProg.helpers[1] | none => false) && true))) = true at hT
      simp only [Bool.and_eq_true, Bool.and_true] at hT
      exact multiDepth_contradiction cert hT.1.2.2 hT.2.1
  · intro fcert ec hs initSp cert
    cases hT : checkSpillProgFrame fcert ec hs initSp cert multiDepthProg with
    | false => rfl
    | true =>
      exfalso
      change (decide (cert.frameLo ≤ 0x300000000) &&
        (decide (cert.entry.summary.calleeParams = #[0]) &&
          (match lookupKey cert.entry.blocks 0 with | some e => cert.entry.summary.calleeEntry.le e | none => false) &&
          ((match (lookupKey cert.entry.blocks 0).bind (fun e0 =>
              (callStep cert cert.entry.sp e0 (some 1) "hA" #[0]).bind (fun e1 =>
              (callStep cert cert.entry.sp e1 (some 2) "hB" #[0]).bind some)) with
            | none => false
            | some exitEnv => checkSpillTerm cert.entry multiDepthProg.entry.blocks exitEnv (.ret 2)) && true)) &&
        ((match lookupKey cert.helpers "hA" with
          | some hfcA =>
            decide (hfcA.summary.calleeParams = #[0]) &&
            (match lookupKey hfcA.blocks 0 with | some e => hfcA.summary.calleeEntry.le e | none => false) &&
            ((match (lookupKey hfcA.blocks 0).bind (fun a0 =>
              (callStep cert hfcA.sp a0 (some 1) "hB" #[0]).bind some) with
            | none => false
            | some exitEnv => checkSpillTerm hfcA multiDepthProg.helpers[0].blocks exitEnv (.ret 1)) && true)
          | none => false) &&
         ((match lookupKey cert.helpers "hB" with
           | some hfcB =>
             decide (hfcB.summary.calleeParams = #[0]) &&
             (match lookupKey hfcB.blocks 0 with | some e => hfcB.summary.calleeEntry.le e | none => false) &&
             ((match (lookupKey hfcB.blocks 0).bind some with
               | none => false
               | some exitEnv => checkSpillTerm hfcB multiDepthProg.helpers[1].blocks exitEnv (.ret 0)) && true)
           | none => false) && true))) = true at hT
      simp only [Bool.and_eq_true, Bool.and_true] at hT
      exact multiDepth_contradiction cert hT.1.2.2 hT.2.1

/-- **Corollary 1b**: Neither `FullCursorReplayCertificate` nor `FullReplayCertificate` can
    exist for `multiDepthProg`. -/
theorem multiDepth_no_fullCertificates :
    (∀ c : FullCursorReplayCertificate, c.optReplay.optProg ≠ multiDepthProg) ∧
    (∀ c : FullReplayCertificate, c.optReplay.optProg ≠ multiDepthProg) := by
  refine ⟨fun c hEq => ?_, fun c hEq => ?_⟩
  · have hT := c.hSpillProgFrame
    rw [hEq, multiDepth_no_spillCert.2] at hT
    cases hT
  · have hT := c.hSpillProg
    rw [hEq, multiDepth_no_spillCert.1] at hT
    cases hT

/-! ## 2. Cross-Helper Spill-Interval Union Obstruction (`frameSpillPrivate` refutes `AccessSafe`) -/

/-- **Theorem 2 (Semantic, independent of `checkSpillProgFrame`)**:
    If ANY helper `hc2 ∈ hs` has a non-empty spill region `[sp - fcTotal hc2, sp - fcBase hc2)`
    containing `off` (e.g. `matcher`: `fn_6_` at `-24` vs `fn_3_` spill `[-64, 0)`), then
    `frameSpillPrivate fcert ec hs initStackSp` marks `ir.stackPtr + signExt16 off` as PRIVATE
    at EVERY depth `1 ≤ d ≤ fcert.maxDepth`.
    Consequently, `stmtMemDisjointFromSpills (frameSpillPrivate ...) ir (.loadStack sz dst off)`
    is provably `False` — no `RuntimeAdmissibility` or `FullCursorReplayCertificate` can exist
    for any execution reaching that statement! -/
theorem crossHelper_frameSpillPrivate_refutes_access
    (fcert : FrameLayoutCert) (ec : FuncCert) (hs : List FuncCert) (initStackSp : UInt64)
    (d : Nat) (hd1 : 1 ≤ d) (hdMax : d ≤ fcert.maxDepth)
    (hc2 : FuncCert) (hMem2 : hc2 ∈ hs)
    (sz : MemSize) (dst : VReg) (off : Int16)
    (hOffLo : -(fcTotal hc2 : Int) ≤ off.toInt)
    (hOffHi : off.toInt + 8 ≤ -(fcBase hc2 : Int))
    (ir : IRState)
    (hSp : ir.stackPtr = initStackSp + 4096 * UInt64.ofNat d) :
    ¬ stmtMemDisjointFromSpills (frameSpillPrivate fcert ec hs initStackSp) ir
        (.loadStack sz dst off) := by
  intro hDisj
  have hSzPos : 0 < memSizeNat sz := by cases sz <;> decide
  have h0 := hDisj 0 hSzPos
  apply h0
  refine Or.inr ⟨d, hd1, hdMax, hc2, hMem2, off, 0, hOffLo, by omega, by decide, ?_⟩
  rw [hSp]

/-! ## 3. Dynamic Account-Stride Collapse (`parseIxOnly` loop verbatim from `EvilMatcher.handleEvil`) -/

/-- Exact `parseIxOnly` account-skipping loop extracted verbatim from `Percolator.EvilMatcher.handleEvil`
    (`bb0, bb1, bb3, bb5, bb6, bb7, bb8, bb10` — shared by all 12/12 Percolator ELFs). -/
def parseIxLoopFunc : Func :=
  { name := "parseIxOnly", labelPrefix := "parseIxOnly", isEntry := true, params := #[0],
    stackAllocBytes := 0, nextVReg := 32,
    blocks := #[
      { id := 0, params := #[],
        stmts := #[.load .b8 2 0 0, .binImm .add64 4 0 8],
        term := .jmp 1 #[4, 2] },
      { id := 1, params := #[5, 6],
        stmts := #[],
        term := .brCmpImm .ne 6 0 3 #[] 10 #[] },
      { id := 3, params := #[],
        stmts := #[.load .b1 13 5 0],
        term := .brCmpImm .ne 13 255 6 #[] 7 #[] },
      { id := 5, params := #[12],
        stmts := #[],
        term := .jmp 8 #[] },
      { id := 6, params := #[],
        stmts := #[.binImm .add64 17 5 8],
        term := .jmp 5 #[17] },
      { id := 7, params := #[],
        stmts := #[.load .b8 21 5 80, .binImm .add64 23 21 10343,
                   .binImm .and64 25 23 (-8), .binOp .add64 26 5 25],
        term := .jmp 5 #[26] },
      { id := 8, params := #[],
        stmts := #[.binImm .add64 29 6 (-1)],
        term := .jmp 1 #[12, 29] },
      { id := 10, params := #[],
        stmts := #[.load .b8 31 5 0],
        term := .ret 31 }
    ] }

def parseIxLoopProg : Program :=
  { entry := parseIxLoopFunc, helpers := #[], rodata := .empty }

private theorem spillVal_le_unknown_eq {b : SpillVal} (h : SpillVal.le .unknown b = true) :
    b = .unknown := by
  unfold SpillVal.le at h
  split at h
  · rename_i hT
    simp only [Bool.or_eq_true, beq_iff_eq] at hT
    rcases hT with (h1 | h2) | h3
    · cases h1
    · exact h2
    · exact h3.symm
  · cases b <;> simp [spillAddr] at h

private theorem spillEnv_get_of_le_unknown {a b : SpillEnv} {r : VReg}
    (hLe : a.le b = true) (hUnk : a.get r = .unknown) : b.get r = .unknown := by
  by_cases hMem : ∃ v, (r, v) ∈ b.entries
  · rcases hMem with ⟨v, hv⟩
    have h1 := List.all_eq_true.mp hLe (r, v) hv
    rw [hUnk] at h1
    exact spillVal_le_unknown_eq h1
  · unfold SpillEnv.get
    clear hLe hUnk
    cases b with
    | mk entries =>
      dsimp only at hMem ⊢
      induction entries with
      | nil => rfl
      | cons kv rest ih =>
        rcases kv with ⟨k, v⟩
        have hne : k ≠ r := fun hEq => hMem ⟨v, hEq ▸ List.mem_cons_self⟩
        simp only [SpillEnv.getList, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact ih fun ⟨v', hv'⟩ => hMem ⟨v', List.mem_cons_of_mem _ hv'⟩

private def plainStep (acc : Int → Nat → SpillEnv → Stmt → Bool) (cert : SpillProgCert)
    (sp : Int) (sa : Nat) (env : SpillEnv) (s : Stmt) : Option SpillEnv :=
  let postEnv := spillStmtEnv sp cert.frameLo sa env s
  if checkSpillStmt sp cert.frameLo sa env postEnv s && acc sp sa env s then some postEnv else none

private theorem plainStep_eq {acc cert sp sa env s env'}
    (h : plainStep acc cert sp sa env s = some env') :
    env' = spillStmtEnv sp cert.frameLo sa env s := by
  unfold plainStep at h
  dsimp only at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

private theorem parseIxLoop_find5 :
    findBlock? parseIxLoopFunc.blocks.toList 5 = some parseIxLoopFunc.blocks[3] := rfl
private theorem parseIxLoop_find8 :
    findBlock? parseIxLoopFunc.blocks.toList 8 = some parseIxLoopFunc.blocks[6] := rfl
private theorem parseIxLoop_find1 :
    findBlock? parseIxLoopFunc.blocks.toList 1 = some parseIxLoopFunc.blocks[1] := rfl
private theorem parseIxLoop_find10 :
    findBlock? parseIxLoopFunc.blocks.toList 10 = some parseIxLoopFunc.blocks[7] := rfl

private theorem parseIxLoop_contradiction (acc : Int → Nat → SpillEnv → Stmt → Bool)
    (hAccUnk : ∀ sp sa env sz d r o, env.get r = .unknown → acc sp sa env (.load sz d r o) = false)
    (cert : SpillProgCert)
    (hBlk1 : (match (lookupKey cert.entry.blocks 1).bind some with
      | none => false
      | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.brCmpImm .ne 6 0 3 #[] 10 #[])) = true)
    (hBlk5 : (match (lookupKey cert.entry.blocks 5).bind some with
      | none => false
      | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.jmp 8 #[])) = true)
    (hBlk7 : (match (lookupKey cert.entry.blocks 7).bind (fun e7 =>
        (plainStep acc cert cert.entry.sp 0 e7 (.load .b8 21 5 80)).bind (fun e7a =>
        (plainStep acc cert cert.entry.sp 0 e7a (.binImm .add64 23 21 10343)).bind (fun e7b =>
        (plainStep acc cert cert.entry.sp 0 e7b (.binImm .and64 25 23 (-8))).bind (fun e7c =>
        (plainStep acc cert cert.entry.sp 0 e7c (.binOp .add64 26 5 25)).bind some)))) with
      | none => false
      | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.jmp 5 #[26])) = true)
    (hBlk8 : (match (lookupKey cert.entry.blocks 8).bind (fun e8 =>
        (plainStep acc cert cert.entry.sp 0 e8 (.binImm .add64 29 6 (-1))).bind some) with
      | none => false
      | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.jmp 1 #[12, 29])) = true)
    (hBlk10 : (match (lookupKey cert.entry.blocks 10).bind (fun e10 =>
        (plainStep acc cert cert.entry.sp 0 e10 (.load .b8 31 5 0)).bind some) with
      | none => false
      | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.ret 31)) = true) :
    False := by
  cases hE7 : lookupKey cert.entry.blocks 7 with
  | none => simp [hE7] at hBlk7
  | some e7 =>
    simp only [hE7, Option.bind_some] at hBlk7
    cases hStep1 : plainStep acc cert cert.entry.sp 0 e7 (.load .b8 21 5 80) with
    | none => simp [hStep1] at hBlk7
    | some e7a =>
      simp only [hStep1, Option.bind_some] at hBlk7
      cases hStep2 : plainStep acc cert cert.entry.sp 0 e7a (.binImm .add64 23 21 10343) with
      | none => simp [hStep2] at hBlk7
      | some e7b =>
        simp only [hStep2, Option.bind_some] at hBlk7
        cases hStep3 : plainStep acc cert cert.entry.sp 0 e7b (.binImm .and64 25 23 (-8)) with
        | none => simp [hStep3] at hBlk7
        | some e7c =>
          simp only [hStep3, Option.bind_some] at hBlk7
          cases hStep4 : plainStep acc cert cert.entry.sp 0 e7c (.binOp .add64 26 5 25) with
          | none => simp [hStep4] at hBlk7
          | some exit7 =>
            have hEq1 := plainStep_eq hStep1
            have hEq2 := plainStep_eq hStep2
            have hEq3 := plainStep_eq hStep3
            have hEq4 := plainStep_eq hStep4
            subst hEq1 hEq2 hEq3 hEq4
            simp only [hStep4, Option.bind_some, checkSpillTerm, checkEdgeTo, parseIxLoop_find5] at hBlk7
            cases hE5 : lookupKey cert.entry.blocks 5 with
            | none => simp [hE5] at hBlk7
            | some e5 =>
              simp only [hE5, checkSpillEdge, Bool.and_eq_true] at hBlk7
              have hV26 : (spillStmtEnv cert.entry.sp cert.frameLo 0
                  (spillStmtEnv cert.entry.sp cert.frameLo 0
                    (spillStmtEnv cert.entry.sp cert.frameLo 0
                      (spillStmtEnv cert.entry.sp cert.frameLo 0 e7 (.load .b8 21 5 80))
                      (.binImm .add64 23 21 10343))
                    (.binImm .and64 25 23 (-8)))
                  (.binOp .add64 26 5 25)).get 26 = .unknown := by
                simp [spillStmtEnv, SpillEnv.get, SpillEnv.set, SpillEnv.getList, spillBinTransfer, spillAddr]
              have hE5_12 : e5.get 12 = .unknown :=
                spillEnv_get_of_le_unknown hBlk7.2
                  (by simpa [parseIxLoopFunc, bindSpillParams, SpillEnv.get, SpillEnv.set, SpillEnv.getList] using hV26)
              simp only [hE5, Option.bind_some, checkSpillTerm, checkEdgeTo, parseIxLoop_find8] at hBlk5
              cases hE8 : lookupKey cert.entry.blocks 8 with
              | none => simp [hE8] at hBlk5
              | some e8 =>
                simp only [hE8, checkSpillEdge, Bool.and_eq_true] at hBlk5
                have hE8_12 : e8.get 12 = .unknown :=
                  spillEnv_get_of_le_unknown hBlk5.2 (by simpa [parseIxLoopFunc, bindSpillParams] using hE5_12)
                simp only [hE8, Option.bind_some] at hBlk8
                cases hStep8 : plainStep acc cert cert.entry.sp 0 e8 (.binImm .add64 29 6 (-1)) with
                | none => simp [hStep8] at hBlk8
                | some exit8 =>
                  have hEq8 := plainStep_eq hStep8
                  subst hEq8
                  simp only [hStep8, Option.bind_some, checkSpillTerm, checkEdgeTo, parseIxLoop_find1] at hBlk8
                  cases hE1 : lookupKey cert.entry.blocks 1 with
                  | none => simp [hE1] at hBlk8
                  | some e1 =>
                    simp only [hE1, checkSpillEdge, Bool.and_eq_true] at hBlk8
                    have hX8_12 : (spillStmtEnv cert.entry.sp cert.frameLo 0 e8 (.binImm .add64 29 6 (-1))).get 12 = .unknown := by
                      simpa [spillStmtEnv, SpillEnv.get, SpillEnv.set, SpillEnv.getList] using hE8_12
                    have hE1_5 : e1.get 5 = .unknown :=
                      spillEnv_get_of_le_unknown hBlk8.2
                        (by simpa [parseIxLoopFunc, bindSpillParams, SpillEnv.get, SpillEnv.set, SpillEnv.getList] using hX8_12)
                    simp only [hE1, Option.bind_some, checkSpillTerm, Bool.and_eq_true, checkEdgeTo,
                      parseIxLoop_find10] at hBlk1
                    cases hE10 : lookupKey cert.entry.blocks 10 with
                    | none => simp [hE10] at hBlk1
                    | some e10 =>
                      simp only [hE10, checkSpillEdge, Bool.and_eq_true] at hBlk1
                      have hE10_5 : e10.get 5 = .unknown :=
                        spillEnv_get_of_le_unknown hBlk1.2.2 (by simpa [parseIxLoopFunc, bindSpillParams] using hE1_5)
                      simp only [hE10, Option.bind_some] at hBlk10
                      unfold plainStep at hBlk10
                      rw [hAccUnk _ _ _ _ _ _ _ hE10_5] at hBlk10
                      simp at hBlk10

/-- **Theorem 3**: On the exact `parseIxOnly` account-skipping loop emitted in all 12/12
    Percolator ELFs, BOTH `checkSpillProg` and `checkSpillProgFrame` return `false` for
    EVERY `SpillProgCert`! -/
theorem parseIxLoop_no_spillCert :
    (∀ cert, checkSpillProg cert parseIxLoopProg = false) ∧
    (∀ fcert ec hs initSp cert, checkSpillProgFrame fcert ec hs initSp cert parseIxLoopProg = false) := by
  constructor
  · intro cert
    cases hT : checkSpillProg cert parseIxLoopProg with
    | false => rfl
    | true =>
      exfalso
      let acc : Int → Nat → SpillEnv → Stmt → Bool := fun sp sa e s => checkSpillAccess sp cert.frameLo sa e s 0
      change (decide (cert.frameLo ≤ 0x300000000) &&
        (decide (cert.entry.summary.calleeParams = #[0]) &&
          (match lookupKey cert.entry.blocks 0 with | some e => cert.entry.summary.calleeEntry.le e | none => false) &&
          (checkSpillBlock cert cert.entry 0 parseIxLoopFunc.blocks parseIxLoopFunc.blocks[0] &&
           ((match (lookupKey cert.entry.blocks 1).bind some with
              | none => false
              | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.brCmpImm .ne 6 0 3 #[] 10 #[])) &&
            (checkSpillBlock cert cert.entry 0 parseIxLoopFunc.blocks parseIxLoopFunc.blocks[2] &&
             ((match (lookupKey cert.entry.blocks 5).bind some with
                | none => false
                | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.jmp 8 #[])) &&
              (checkSpillBlock cert cert.entry 0 parseIxLoopFunc.blocks parseIxLoopFunc.blocks[4] &&
               ((match (lookupKey cert.entry.blocks 7).bind (fun e7 =>
                   (plainStep acc cert cert.entry.sp 0 e7 (.load .b8 21 5 80)).bind (fun e7a =>
                   (plainStep acc cert cert.entry.sp 0 e7a (.binImm .add64 23 21 10343)).bind (fun e7b =>
                   (plainStep acc cert cert.entry.sp 0 e7b (.binImm .and64 25 23 (-8))).bind (fun e7c =>
                   (plainStep acc cert cert.entry.sp 0 e7c (.binOp .add64 26 5 25)).bind some)))) with
                 | none => false
                 | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.jmp 5 #[26])) &&
                ((match (lookupKey cert.entry.blocks 8).bind (fun e8 =>
                    (plainStep acc cert cert.entry.sp 0 e8 (.binImm .add64 29 6 (-1))).bind some) with
                  | none => false
                  | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.jmp 1 #[12, 29])) &&
                 ((match (lookupKey cert.entry.blocks 10).bind (fun e10 =>
                     (plainStep acc cert cert.entry.sp 0 e10 (.load .b8 31 5 0)).bind some) with
                   | none => false
                   | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.ret 31)) && true))))))))) &&
        true) = true at hT
      simp only [Bool.and_eq_true, Bool.and_true] at hT
      exact parseIxLoop_contradiction acc (fun sp _ env sz _ r o hUnk => by
        simp [acc, checkSpillAccess, spillAccessOk, spillShiftAddr, hUnk, spillAddr, spillWritable]
        cases sz <;> decide) cert hT.2.2.2.1 hT.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2
  · intro fcert ec hs initSp cert
    cases hT : checkSpillProgFrame fcert ec hs initSp cert parseIxLoopProg with
    | false => rfl
    | true =>
      exfalso
      let spills := spillIntervalsOf fcert ec hs initSp
      let acc : Int → Nat → SpillEnv → Stmt → Bool := fun sp sa e s => checkSpillAccessFrame sp cert.frameLo sa 0 spills e s
      change (decide (cert.frameLo ≤ 0x300000000) &&
        (decide (cert.entry.summary.calleeParams = #[0]) &&
          (match lookupKey cert.entry.blocks 0 with | some e => cert.entry.summary.calleeEntry.le e | none => false) &&
          ((match (lookupKey cert.entry.blocks 0).bind (fun e0 =>
              (plainStep acc cert cert.entry.sp 0 e0 (.load .b8 2 0 0)).bind (fun e0a =>
              (plainStep acc cert cert.entry.sp 0 e0a (.binImm .add64 4 0 8)).bind some)) with
            | none => false
            | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.jmp 1 #[4, 2])) &&
           ((match (lookupKey cert.entry.blocks 1).bind some with
              | none => false
              | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.brCmpImm .ne 6 0 3 #[] 10 #[])) &&
            ((match (lookupKey cert.entry.blocks 3).bind (fun e3 =>
                (plainStep acc cert cert.entry.sp 0 e3 (.load .b1 13 5 0)).bind some) with
              | none => false
              | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.brCmpImm .ne 13 255 6 #[] 7 #[])) &&
             ((match (lookupKey cert.entry.blocks 5).bind some with
                | none => false
                | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.jmp 8 #[])) &&
              ((match (lookupKey cert.entry.blocks 6).bind (fun e6 =>
                  (plainStep acc cert cert.entry.sp 0 e6 (.binImm .add64 17 5 8)).bind some) with
                | none => false
                | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.jmp 5 #[17])) &&
               ((match (lookupKey cert.entry.blocks 7).bind (fun e7 =>
                   (plainStep acc cert cert.entry.sp 0 e7 (.load .b8 21 5 80)).bind (fun e7a =>
                   (plainStep acc cert cert.entry.sp 0 e7a (.binImm .add64 23 21 10343)).bind (fun e7b =>
                   (plainStep acc cert cert.entry.sp 0 e7b (.binImm .and64 25 23 (-8))).bind (fun e7c =>
                   (plainStep acc cert cert.entry.sp 0 e7c (.binOp .add64 26 5 25)).bind some)))) with
                 | none => false
                 | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.jmp 5 #[26])) &&
                ((match (lookupKey cert.entry.blocks 8).bind (fun e8 =>
                    (plainStep acc cert cert.entry.sp 0 e8 (.binImm .add64 29 6 (-1))).bind some) with
                  | none => false
                  | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.jmp 1 #[12, 29])) &&
                 ((match (lookupKey cert.entry.blocks 10).bind (fun e10 =>
                     (plainStep acc cert cert.entry.sp 0 e10 (.load .b8 31 5 0)).bind some) with
                   | none => false
                   | some exitEnv => checkSpillTerm cert.entry parseIxLoopFunc.blocks exitEnv (.ret 31)) && true))))))))) &&
        true) = true at hT
      simp only [Bool.and_eq_true, Bool.and_true] at hT
      exact parseIxLoop_contradiction acc (fun sp _ env sz _ r o hUnk => by
        simp [acc, checkSpillAccessFrame, spillAccessOkFrame, spillShiftAddr, hUnk, spillAddr, spillWritable]
        cases sz <;> decide) cert hT.2.2.2.1 hT.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.1 hT.2.2.2.2.2.2.2.2.2

/-! ## 4. Direct-ABI Return Slot vs `frameLo = 0x300000000` & `backendPrivate` (`EvilMatcher`) -/

/-- Exact entry skeleton of `Percolator.EvilMatcher.entrypoint` (`stackAllocBytes = 16`,
    `bb2: loadStack .b8 v3 (-8)`). -/
def evilEntrySkeleton : Program :=
  { entry :=
      { name := "Percolator.EvilMatcher.entrypoint", labelPrefix := "", isEntry := true,
        params := #[0], stackAllocBytes := 16, nextVReg := 4,
        blocks := #[{ id := 0, params := #[],
                      stmts := #[.loadStack .b8 3 (-8)],
                      term := .ret 3 }] },
    helpers := #[], rodata := .empty }

/-- **Theorem 4a**: No `FullReplayCertificate` can exist for `evilEntrySkeleton` (or any
    `directAbi` program whose entry executes `.loadStack`), because `c.hSpillFrameHi`
    fixes `frameLo = 0x300000000` while `c.hSpillEntrySp` fixes `sp = 0x200001000`. -/
theorem directAbi_entryLoadStack_no_FullReplayCertificate :
    ∀ c : FullReplayCertificate, c.optReplay.optProg ≠ evilEntrySkeleton := by
  intro c hEq
  have hT := c.hSpillProg
  rw [hEq] at hT
  let acc : Int → Nat → SpillEnv → Stmt → Bool :=
    fun sp sa e s => checkSpillAccess sp c.spillCert.frameLo sa e s 0
  change (decide (c.spillCert.frameLo ≤ 0x300000000) &&
    (decide (c.spillCert.entry.summary.calleeParams = #[0]) &&
      (match lookupKey c.spillCert.entry.blocks 0 with
       | some e => c.spillCert.entry.summary.calleeEntry.le e | none => false) &&
      ((match (lookupKey c.spillCert.entry.blocks 0).bind (fun e0 =>
          (plainStep acc c.spillCert c.spillCert.entry.sp 16 e0 (.loadStack .b8 3 (-8))).bind some) with
        | none => false
        | some exitEnv => checkSpillTerm c.spillCert.entry evilEntrySkeleton.entry.blocks exitEnv (.ret 3)) && true)) &&
    true) = true at hT
  simp only [Bool.and_eq_true, Bool.and_true] at hT
  have hBlk := hT.2.2
  cases hE0 : lookupKey c.spillCert.entry.blocks 0 with
  | none => simp [hE0] at hBlk
  | some e0 =>
    simp only [hE0, Option.bind_some] at hBlk
    unfold plainStep at hBlk
    have hAccFalse : acc c.spillCert.entry.sp 16 e0 (.loadStack .b8 3 (-8)) = false := by
      simp only [acc, checkSpillAccess, spillAccessOk, spillFrameSlot, c.hSpillFrameHi, c.hSpillEntrySp]
      decide
    rw [hAccFalse] at hBlk
    simp at hBlk

/-- **Theorem 4b (Semantic, even WITHOUT `FullReplayCertificate`)**:
    `TypedCertifiedEvilMatcher.certified_evilMatcher_full_replay_chain_commit` (`line 110`)
    fixes `x.privateRegion = backendPrivate` (`[0x200000000, 0x300000000)`).
    Yet `Percolator.EvilMatcher.entrypoint` allocates a 16-byte ABI return slot `[r10 - 16, r10)`
    and executes:
    - `handleEvil` `bb17/bb27/...`: `storeImm .b8 [v1 + 0], 0` (at `0x200000ff0`) on `.ok`,
    - `handleEvil` `bb12/bb40/bb42`: `store .b8 [v1 + 8], err` (at `0x200000ff8`) on `.err`,
    - `entrypoint` `bb2`: `loadStack .b8 v3 (-8)` (at `0x200000ff8`) on `.err`.
    ALL THREE addresses lie inside `backendPrivate`, so `stmtMemDisjointFromSpills backendPrivate`
    is provably `False` on EVERY terminating execution of `EvilMatcher`! -/
theorem evilMatcher_abiReturnSlot_refutes_backendPrivate_access
    (ir : IRState) (dst v1 vErr : VReg)
    (hSp : ir.stackPtr = sbpfInitStackSp)
    (hV1 : ir.vregs v1 = sbpfInitStackSp + signExt16 (-16)) :
    (¬ stmtMemDisjointFromSpills backendPrivate ir (.loadStack .b8 dst (-8))) ∧
    (¬ stmtMemDisjointFromSpills backendPrivate ir (.storeImm .b8 v1 0 0)) ∧
    (¬ stmtMemDisjointFromSpills backendPrivate ir (.store .b8 v1 8 vErr)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hDisj
    exact hDisj 0 (by decide) (by rw [hSp]; exact ⟨by decide, by decide⟩)
  · intro hDisj
    exact hDisj 0 (by decide) (by rw [hV1]; exact ⟨by decide, by decide⟩)
  · intro hDisj
    exact hDisj 0 (by decide) (by rw [hV1]; exact ⟨by decide, by decide⟩)

end WitnessW1

#print axioms WitnessW1.multiDepth_no_spillCert
#print axioms WitnessW1.multiDepth_no_fullCertificates
#print axioms WitnessW1.crossHelper_frameSpillPrivate_refutes_access
#print axioms WitnessW1.parseIxLoop_no_spillCert
#print axioms WitnessW1.directAbi_entryLoadStack_no_FullReplayCertificate
#print axioms WitnessW1.evilMatcher_abiReturnSlot_refutes_backendPrivate_access

/-! ============ Part C ============ -/
namespace WitnessW3

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.ExecutionContract
open LeanSVM.Compiler.LowerCertificate LeanSVM.Compiler.LowerSemantics
open LeanSVM.Compiler.LowerSource LeanSVM.Compiler.LowerObservation
open LeanSVM.Compiler.LowerReachSafety LeanSVM.Compiler.LowerReachClock
open LeanSVM.Compiler.LowerReachEndToEnd LeanSVM.Compiler.LowerCursorDisplaced
open LeanSVM.Compiler.RuntimeFrameSafety LeanSVM.Compiler.StrictElfDischargeCursor

/-! ## 1. Any Stack `rawLoad*` at a Cert Node Refutes `CursorSourceObligations` -/

/-- **Theorem 1**: For ANY `FullCursorReplayCertificate` `c` and ANY `x : Input`, if an
    execution from `MonoState.init` reaches a cert node executing `rawLoadU8/16/32/64` at
    an address below `ACC_MEM_LO` (e.g. any `stackAlloc` buffer in `[STACK_MEM_LO, STACK_MEM_HI)`),
    then `CursorSourceObligations c.cursorBundle c.lowerReplay.ctx x` is provably `False`
    (via `.acc` alone — independent of `#74`'s `AllocationReady` / `SrcBumpReady`). -/
theorem stackLoad_refutes_cursorSourceObligations
    (c : FullCursorReplayCertificate) {x : Input}
    (hSrc : CursorSourceObligations c.cursorBundle c.lowerReplay.ctx x)
    {n : LowerNode} (hn : n ∈ c.lowerReplay.ctx.cert.nodes.toList)
    {dst : MonoVar} {fn : Lean.Name} {args : List MonoAtom} {body : MonoCode}
    (hsrc : n.srcCode = .letBind dst (.app fn args) body)
    {w : MemSize} (hLoad : loadOps.lookup fn = some w)
    {env : MonoEnv} {k : MonoKont} {mc : MonoMach}
    (hR : MonoStepStar c.lowerReplay.ctx.source c.lowerReplay.ctx.rodata
      (MonoState.init c.lowerReplay.ctx.source x) (.running n.srcCode env k mc))
    {addr : Ptr} (hAddr : args.head?.bind (evalAtom env) = some (.scalar addr))
    (hBelow : addr.toNat < ACC_MEM_LO.toNat) :
    False := by
  have hBnd := (hSrc.acc _ hR).1 n hn dst fn args body env k mc w addr rfl hsrc hLoad hAddr
  have hGe : ACC_MEM_LO.toNat ≤ addr.toNat := hBnd.1
  omega

/-! ## 2. Any Stack-Descriptor `sol_sha256` at a Cert Node Refutes `CursorSourceObligations` -/

/-- **Theorem 2**: For ANY `FullCursorReplayCertificate` `c` and ANY `x : Input`, if an
    execution reaches a cert node executing `sol_sha256(p, cnt, out)` with `cnt ≥ 1` and
    slice-descriptor pointer `p` below `ACC_MEM_LO` (e.g. `p ← stackAlloc 16`), then
    `CursorSourceObligations c.cursorBundle c.lowerReplay.ctx x` is provably `False`. -/
theorem stackSha256_refutes_cursorSourceObligations
    (c : FullCursorReplayCertificate) {x : Input}
    (hSrc : CursorSourceObligations c.cursorBundle c.lowerReplay.ctx x)
    {n : LowerNode} (hn : n ∈ c.lowerReplay.ctx.cert.nodes.toList)
    {dst : MonoVar} {args : List MonoAtom} {body : MonoCode}
    (hsrc : n.srcCode = .letBind dst (.externCall "sol_sha256" args) body)
    {env : MonoEnv} {k : MonoKont} {mc : MonoMach}
    (hR : MonoStepStar c.lowerReplay.ctx.source c.lowerReplay.ctx.rodata
      (MonoState.init c.lowerReplay.ctx.source x) (.running n.srcCode env k mc))
    {p cnt out : Ptr} (hArgs : evalAtoms env args = some [.scalar p, .scalar cnt, .scalar out])
    (hCnt : 0 < cnt.toNat)
    (hBelow : p.toNat < ACC_MEM_LO.toNat) :
    False := by
  have hSlices := (hSrc.acc _ hR).2 n hn dst args body env k mc p cnt out rfl hsrc hArgs
  cases hN : cnt.toNat with
  | zero => omega
  | succ m =>
    rw [hN] at hSlices
    have hGe : ACC_MEM_LO.toNat ≤ p.toNat := hSlices.1.1
    omega

/-! ## 3. Concrete 2-Step `MonoStepStar` Witness Refuting BOTH `BoundaryAddrsInAccountMem` AND `lowerPrivate` -/

/-- Minimal `MonoProgram` executing `buf ← rawStackAlloc 40; v ← rawLoadU64 buf; ret v`
    (extracting the scalar pointer from `SvmStep.ok` via `.proj 0`). -/
def loadCode : MonoCode :=
  .letBind 3 (.app `LeanSVM.rawLoadU64 [.var 2]) (.ret 3)

def projCode : MonoCode :=
  .letBind 2 (.proj 0 1) loadCode

def allocLoadCode : MonoCode :=
  .letBind 1 (.app `LeanSVM.rawStackAlloc [.lit (.uint64 40)]) projCode

def allocLoadMonoProg : MonoProgram :=
  { entry := `allocLoadEntry,
    decls := [{ name := `allocLoadEntry, params := [0], body := allocLoadCode }] }

/-- **Theorem 3 (Concrete `MonoStepStar`)**: Starting from `MonoState.init allocLoadMonoProg x`
    with `x.initStackSp = sbpfInitStackSp`, execution reaches `loadCode` in 2 steps with
    `buf = sbpfInitStackSp - 40 = 0x200000fd8`, which:
    (a) refutes `BoundaryAddrsInAccountMem ctx` for ANY `ctx` whose `cert.nodes` contains `loadCode`, AND
    (b) refutes `BoundaryLoadsOutsidePrivate ctx { x with privateRegion := lowerPrivate fcert x }`
        for ANY `fcert` with `40 ≤ fcert.maxFrameBytes ≤ 4096` (even without `BoundaryAddrsInAccountMem`!). -/
theorem concrete_stackAlloc_load_refutes_both
    (ctx : LowerCtx) (hSrcEq : ctx.source = allocLoadMonoProg)
    (n : LowerNode) (hn : n ∈ ctx.cert.nodes.toList) (hCode : n.srcCode = loadCode)
    (x : Input) (hSp : x.initStackSp = sbpfInitStackSp)
    (fcert : FrameLayoutCert) (hF40 : 40 ≤ fcert.maxFrameBytes) (hFMax : fcert.maxFrameBytes ≤ 4096) :
    (∃ ms, MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x) ms ∧
      ¬ BoundaryAddrsInAccountMem ctx ms ∧
      ¬ BoundaryLoadsOutsidePrivate ctx { x with privateRegion := lowerPrivate fcert x } ms) := by
  have hBufVal : sbpfInitStackSp - ((40 + 7) &&& 0xFFFFFFFFFFFFFFF8) = (0x200000fd8 : UInt64) := by decide
  let mc0 : MonoMach := { mem := x.initMem, sp := x.initStackSp, host := x.hostState }
  let nextSp : UInt64 := x.initStackSp - ((40 + 7) &&& 0xFFFFFFFFFFFFFFF8)
  let mc1 : MonoMach := { mc0 with sp := nextSp, host := { mc0.host with stackSp := nextSp } }
  let env0 : MonoEnv := MonoEnv.empty.bind 0 (.scalar x.ptr)
  let env1 : MonoEnv := env0.bind 1 (okVal (.scalar nextSp))
  let env2 : MonoEnv := env1.bind 2 (.scalar nextSp)
  have hInit : MonoState.init ctx.source x = .running allocLoadCode env0 [] mc0 := by
    rw [hSrcEq]
    rfl
  have hS1 : MonoStep ctx.source ctx.rodata (.running allocLoadCode env0 [] mc0)
      (.running projCode env1 [] mc1) := by
    rw [hSrcEq]
    exact MonoStep.letVal (x := okVal (.scalar nextSp)) (mc' := mc1) rfl
  have hS2 : MonoStep ctx.source ctx.rodata (.running projCode env1 [] mc1)
      (.running loadCode env2 [] mc1) := by
    rw [hSrcEq]
    exact MonoStep.letVal (x := .scalar nextSp) (mc' := mc1) rfl
  have hReach : MonoStepStar ctx.source ctx.rodata (MonoState.init ctx.source x)
      (.running loadCode env2 [] mc1) := by
    rw [hInit]
    exact MonoStepStar.step hS1 (MonoStepStar.step hS2 (MonoStepStar.refl _))
  refine ⟨.running loadCode env2 [] mc1, hReach, ?_, ?_⟩
  · -- (a) Refutes `BoundaryAddrsInAccountMem`
    intro hAcc
    have hBnd := hAcc.1 n hn 3 `LeanSVM.rawLoadU64 [.var 2] (.ret 3) env2 [] mc1 .b8 nextSp
      (by rw [hCode]) hCode rfl rfl
    have hGe : ACC_MEM_LO.toNat ≤ nextSp.toNat := hBnd.1
    have hEq : nextSp = (0x200000fd8 : UInt64) := by
      dsimp only [nextSp]; rw [hSp]; exact hBufVal
    rw [hEq] at hGe
    have hLt : (0x200000fd8 : UInt64).toNat < ACC_MEM_LO.toNat := by decide
    omega
  · -- (b) Refutes `BoundaryLoadsOutsidePrivate` under `lowerPrivate fcert x`
    intro hPriv
    have hLoad := (hPriv ⟨n, hn, env2, [], mc1, by rw [hCode]⟩).1
    have hNotPriv := hLoad 3 `LeanSVM.rawLoadU64 [.var 2] (.ret 3) env2 [] mc1 .b8 nextSp
      rfl rfl rfl 0 (by decide)
    apply hNotPriv
    refine ⟨0, Nat.zero_le _, (-40 : Int16), 0, ?_, by decide, by decide, ?_⟩
    · have : ((-40 : Int16)).toInt = -40 := by decide
      omega
    · dsimp only [nextSp]
      rw [hSp]
      decide

end WitnessW3

#print axioms WitnessW3.stackLoad_refutes_cursorSourceObligations
#print axioms WitnessW3.stackSha256_refutes_cursorSourceObligations
#print axioms WitnessW3.concrete_stackAlloc_load_refutes_both

/-! ============ Part D: concrete 1-block instances (Reach discharged) ============ -/
namespace WitnessW2

open LeanSVM LeanSVM.SBPF LeanSVM.Verify LeanSVM.Compiler
open LeanSVM.Compiler.Proofs LeanSVM.Compiler.CompileProofs
open LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.LowerProofs
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramMachine
open LeanSVM.Compiler.ProgramBlockRefinement
open LeanSVM.Compiler.CertifiedAdmissibility LeanSVM.Compiler.ExecutionContract
open LeanSVM.Compiler.RuntimeFrameSafety LeanSVM.Compiler.RuntimeHostHandlers
open LeanSVM.Compiler.RuntimeHostSafety LeanSVM.Compiler.SpillReachability
open LeanSVM.Compiler.StrictElfDischarge LeanSVM.Compiler.StrictElfDischargeCursor

/-! ## 1. Unconstrained `∀ x : Input` in `hostSafe` refutes EVERY `sol_invoke_signed_c` program -/

/-- Minimal 1-block program calling `sol_invoke_signed_c` (same shape as `RuntimeHostSafety.hostWitnessProg`,
    and present in 8/12 Percolator ELFs: `core`, `percolatorVault`, `governanceModule`,
    `oracleAdapter`, `ewmaOracle`, `insuranceModule`, `rewardModule`, `incentivesModule`). -/
def cpiProg : Program :=
  { entry :=
      { name := "entry", labelPrefix := "", isEntry := true, params := #[0],
        stackAllocBytes := 0, nextVReg := 2,
        blocks := #[{ id := 0, params := #[],
                      stmts := #[.syscall (some 1) "sol_invoke_signed_c" #[0]],
                      term := .ret 1 }] },
    helpers := #[], rodata := .empty }

/-- **Theorem 1a**: NO `FullReplayCertificate` can exist for `cpiProg`, because `hostSafe`
    quantifies over arbitrary `x : Input` without `x.hostState.cpiBaselineMem = none`. -/
theorem invokeSigned_no_FullReplayCertificate :
    ∀ c : FullReplayCertificate, c.optReplay.optProg ≠ cpiProg := by
  intro c hEq
  let badHost : Host := { SvmState.empty.toMeta with cpiBaselineMem := some (fun _ => 0) }
  let x : Input :=
    { ptr := ACC_MEM_LO, initMem := fun _ => 0, initStackSp := sbpfInitStackSp,
      rodataBase := 0, hostState := badHost, privateRegion := backendPrivate }
  have hResp : HostRespectsPrivate backendPrivate x.hostState.cpiHandler :=
    defaultCpiHandler_respects_private backendPrivate
  have hReach : Reach c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x
      cpiProg.entry c.machineReplay.entryReplay.fc 0 []
      (.stmts [.syscall (some 1) "sol_invoke_signed_c" #[0]])
      (initFuncIRState cpiProg.entry [x.ptr] x.initMem x.initStackSp x.rodataBase cpiProg.rodata)
      x.hostState := by
    rw [hEq]
    exact Reach.body (b := cpiProg.entry.blocks[0]) Reach.entry rfl
  have hSafe := c.hostSafe x rfl hResp _ _ _ _ _ _ _ _ _ _ hReach
    (initFuncIRState cpiProg.entry [x.ptr] x.initMem x.initStackSp x.rodataBase cpiProg.rodata).mem
    (fun _ _ => rfl) hResp
  have hBase : badHost.cpiBaselineMem = none := hSafe.baselineNone
  cases hBase

/-- **Theorem 1b**: NO `FullCursorReplayCertificate` can exist for `cpiProg` either,
    for the exact same reason (`hostSafe` omits `x.hostState.cpiBaselineMem = none`). -/
theorem invokeSigned_no_FullCursorReplayCertificate :
    ∀ c : FullCursorReplayCertificate, c.optReplay.optProg ≠ cpiProg := by
  intro c hEq
  let priv := cursorSpillPriv c.cursorBundle.frame c.machineReplay sbpfInitStackSp
  let badHost : Host := { SvmState.empty.toMeta with cpiBaselineMem := some (fun _ => 0) }
  let x : Input :=
    { ptr := ACC_MEM_LO, initMem := fun _ => 0, initStackSp := sbpfInitStackSp,
      rodataBase := 0, hostState := badHost, privateRegion := priv }
  have hResp : HostRespectsPrivate priv x.hostState.cpiHandler :=
    defaultCpiHandler_respects_private priv
  have hReach : Reach c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x
      cpiProg.entry c.machineReplay.entryReplay.fc 0 []
      (.stmts [.syscall (some 1) "sol_invoke_signed_c" #[0]])
      (initFuncIRState cpiProg.entry [x.ptr] x.initMem x.initStackSp x.rodataBase cpiProg.rodata)
      x.hostState := by
    rw [hEq]
    exact Reach.body (b := cpiProg.entry.blocks[0]) Reach.entry rfl
  have hSafe := c.hostSafe x rfl hResp _ _ _ _ _ _ _ _ _ _ hReach
    (initFuncIRState cpiProg.entry [x.ptr] x.initMem x.initStackSp x.rodataBase cpiProg.rodata).mem
    (fun _ _ => rfl) hResp
  have hBase : badHost.cpiBaselineMem = none := hSafe.baselineNone
  cases hBase

/-- **Theorem 1c (Unconstrained `x.ptr` in `hostSafe`)**: Even a 1-block `sol_memset_` program
    writing 1 byte at `[x.ptr]` has NO `FullReplayCertificate`, because `hostSafe` does not
    constrain `x.ptr = ACC_MEM_LO` — choosing `x.ptr := STACK_MEM_LO` places the write inside
    `backendPrivate`. -/
def memsetProg : Program :=
  { entry :=
      { name := "entry", labelPrefix := "", isEntry := true, params := #[0],
        stackAllocBytes := 0, nextVReg := 4,
        blocks := #[{ id := 0, params := #[],
                      stmts := #[.constImm 1 0, .constImm 2 1,
                                 .syscall (some 3) "sol_memset_" #[0, 1, 2]],
                      term := .ret 3 }] },
    helpers := #[], rodata := .empty }

theorem memset_unconstrained_ptr_no_FullReplayCertificate :
    ∀ c : FullReplayCertificate, c.optReplay.optProg ≠ memsetProg := by
  intro c hEq
  let x : Input :=
    { ptr := STACK_MEM_LO, initMem := fun _ => 0, initStackSp := sbpfInitStackSp,
      rodataBase := 0, hostState := SvmState.empty.toMeta, privateRegion := backendPrivate }
  have hResp : HostRespectsPrivate backendPrivate x.hostState.cpiHandler :=
    defaultCpiHandler_respects_private backendPrivate
  have hR0 : Reach memsetProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x
      memsetProg.entry c.machineReplay.entryReplay.fc 0 []
      (.stmts [.constImm 1 0, .constImm 2 1, .syscall (some 3) "sol_memset_" #[0, 1, 2]])
      (initFuncIRState memsetProg.entry [x.ptr] x.initMem x.initStackSp x.rodataBase memsetProg.rodata)
      x.hostState :=
    Reach.body (b := memsetProg.entry.blocks[0]) Reach.entry rfl
  let ir2 := ((initFuncIRState memsetProg.entry [x.ptr] x.initMem x.initStackSp
      x.rodataBase memsetProg.rodata).setVReg 1 0).setVReg 2 1
  have hR1 := Reach.plain hR0 (ir' := (initFuncIRState memsetProg.entry [x.ptr] x.initMem x.initStackSp
      x.rodataBase memsetProg.rodata).setVReg 1 0) rfl
  have hR2 := Reach.plain hR1 (ir' := ir2) rfl
  have hReach : Reach c.optReplay.optProg c.machineReplay.entryReplay.fc
      (c.machineReplay.helperReplays.map (·.fc)) x _ _ _ _ _ _ _ := hEq.symm ▸ hR2
  have hSafe := c.hostSafe x rfl hResp _ _ _ _ _ _ _ _ _ _ hReach _ (fun _ _ => rfl) hResp
  have hNoWrite := hSafe STACK_MEM_LO ⟨by decide, by decide⟩
  apply hNoWrite
  exact ⟨0, by decide, by decide⟩

/-! ## 2. 9 of 17 `supportedHostSyscalls` Return Literal `False` in `SyscallArgsSafe` -/

def unmodeledSupportedSyscalls : List String :=
  [ "sol_log_", "sol_log_compute_units_"
  , "sol_memcpy_", "sol_memcmp_"
  , "sol_keccak256", "sol_blake3", "sol_secp256k1_recover"
  , "sol_get_rent_sysvar", "sol_create_program_address" ]

/-- **Theorem 2**: All 9 symbols above are in `ExecutionContract.supportedHostSyscalls`
    (9 of 17), yet `SyscallArgsSafe` evaluates to literal `False` on EVERY one of them. -/
theorem nine_supported_syscalls_unmodeled :
    unmodeledSupportedSyscalls.length = 9 ∧
    supportedHostSyscalls.length = 17 ∧
    (∀ sym ∈ unmodeledSupportedSyscalls, sym ∈ supportedHostSyscalls) ∧
    (∀ sym ∈ unmodeledSupportedSyscalls,
      ∀ priv a env irM machM, ¬ SyscallArgsSafe priv sym a env irM machM) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro sym hMem
    simp only [unmodeledSupportedSyscalls, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  · intro sym hMem priv a env irM machM hSafe
    simp only [unmodeledSupportedSyscalls, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact hSafe

/-! ## 3. `SyscallPreservesRodata` Is Provably `False` for ANY Non-Empty `.rodata` + Memory-Writing Syscall -/

/-- **Theorem 3a (Universal)**: For ANY `Program` `p` with `0 < p.rodata.size` and
    `8 + p.rodata.size ≤ STACK_MEM_LO.toNat` containing `.syscall dst "sol_get_clock_sysvar" args`
    in ANY block of `p.entry` or `p.helpers` (even unreachable dead code!),
    `SyscallPreservesRodata p 8` is provably `False`! -/
theorem syscallPreservesRodata_clock_false
    (p : Program) (hRoPos : 0 < p.rodata.size)
    (hRoBound : (8 : UInt64).toNat + p.rodata.size ≤ STACK_MEM_LO.toNat)
    (f : Func) (hf : f ∈ p.entry :: p.helpers.toList)
    (b : Block) (hb : b ∈ f.blocks.toList)
    (dst : Option VReg) (args : Array VReg)
    (hSys : Stmt.syscall dst "sol_get_clock_sysvar" args ∈ b.stmts.toList) :
    ¬ SyscallPreservesRodata p 8 := by
  intro hPres
  have hStackLoLt : STACK_MEM_LO.toNat < 2 ^ 64 := by decide
  let b0 : UInt8 := rodataByte p.rodata 0
  let badByte : UInt8 := b0 + 1
  let badHost : Host := { SvmState.empty.toMeta with slot := badByte.toUInt64 }
  let mem0 : UInt64 → UInt8 := fun a =>
    if 8 ≤ a.toNat ∧ a.toNat < 8 + p.rodata.size then
      rodataByte p.rodata (a.toNat - 8)
    else 0
  have hMir0 : RodataMirror mem0 8 p.rodata := by
    intro k hk
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h8k : ((8 : UInt64) + UInt64.ofNat k).toNat = 8 + k := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat', h8,
        Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    dsimp only [mem0]
    have hCond : 8 ≤ 8 + k ∧ 8 + k < 8 + p.rodata.size := by omega
    simp only [h8k, hCond, and_self, ↓reduceIte]
    have hIdx : 8 + k - 8 = k := by omega
    rw [hIdx]
  -- Calling `sol_get_clock_sysvar` with dst = 8 (nonzero, < ACC_MEM_LO, 8-byte aligned) overwrites mem[8] with `badByte`
  have hCall : ∃ mem' env',
      solanaSyscallSem.call "sol_get_clock_sysvar" (8, 0, 0, 0, 0) mem0 badHost = some (0, mem', env') ∧
      mem' 8 = badByte := by
    refine ⟨_, _, rfl, ?_⟩
    -- Unfold `sysGetClockSysvar 8` writing 5 little-endian U64 words (`slot` at offset 0 = addr 8)
    change ((((((SvmState.ofMemMeta mem0 badHost).writeU64 8 badByte.toUInt64).writeU64 (8 + 8) 0).writeU64
      (8 + 16) 0).writeU64 (8 + 24) 0).writeU64 (8 + 32) 0).mem 8 = badByte
    have hNe64 : ∀ base : UInt64,
        ((8 : UInt64) == base) = false → ((8 : UInt64) == base + 1) = false →
        ((8 : UInt64) == base + 2) = false → ((8 : UInt64) == base + 2 + 1) = false →
        ((8 : UInt64) == base + 4) = false → ((8 : UInt64) == base + 4 + 1) = false →
        ((8 : UInt64) == base + 4 + 2) = false → ((8 : UInt64) == base + 4 + 2 + 1) = false →
        ∀ (s : SvmState) (v : UInt64), (s.writeU64 base v).mem 8 = s.mem 8 := by
      intro base h0 h1 h2 h3 h4 h5 h6 h7 s v
      simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
        h0, h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte]
    rw [hNe64 (8 + 32) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hNe64 (8 + 24) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hNe64 (8 + 16) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hNe64 (8 + 8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have h81 : ((8 : UInt64) == 8 + 1) = false := by decide
    have h82 : ((8 : UInt64) == 8 + 2) = false := by decide
    have h83 : ((8 : UInt64) == 8 + 2 + 1) = false := by decide
    have h84 : ((8 : UInt64) == 8 + 4) = false := by decide
    have h85 : ((8 : UInt64) == 8 + 4 + 1) = false := by decide
    have h86 : ((8 : UInt64) == 8 + 4 + 2) = false := by decide
    have h87 : ((8 : UInt64) == 8 + 4 + 2 + 1) = false := by decide
    simp only [SvmState.writeU64, SvmState.writeU32, SvmState.writeU16, SvmState.writeU8,
      h81, h82, h83, h84, h85, h86, h87, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    -- Low byte of `badByte.toUInt64` is `badByte`
    apply UInt8.toNat_inj.mp
    have hLt := badByte.toNat_lt
    simp only [UInt16.toNat_toUInt8, UInt32.toNat_toUInt16, UInt64.toNat_toUInt32, UInt8.toNat_toUInt64]
    omega
  obtain ⟨mem', env', hSysCall, hMem8⟩ := hCall
  have hMir' := hPres f hf b hb dst "sol_get_clock_sysvar" args hSys (8, 0, 0, 0, 0) mem0 badHost 0 mem' env' hSysCall hMir0
  have hAt0 := hMir' 0 hRoPos
  rw [show (8 : UInt64) + UInt64.ofNat 0 = 8 from rfl, hMem8] at hAt0
  have hNe : badByte ≠ b0 := by
    intro hEq
    have hN := congrArg UInt8.toNat hEq
    have h1 : badByte.toNat = (b0.toNat + 1) % 256 := rfl
    have hLt := b0.toNat_lt
    omega
  exact hNe hAt0

/-- **Corollary 3b**: NO `FullCursorReplayCertificate` can exist for ANY program with
    non-empty `.rodata` (`0 < rodata.size` and `8 + rodata.size ≤ STACK_MEM_LO`) that
    contains `"sol_get_clock_sysvar"` anywhere in `entry` or `helpers` (even unreachable!). -/
theorem rodataWithClock_no_FullCursorReplayCertificate
    (c : FullCursorReplayCertificate)
    (hRoPos : 0 < c.optReplay.optProg.rodata.size)
    (hRoBound : (8 : UInt64).toNat + c.optReplay.optProg.rodata.size ≤ STACK_MEM_LO.toNat)
    (f : Func) (hf : f ∈ c.optReplay.optProg.entry :: c.optReplay.optProg.helpers.toList)
    (b : Block) (hb : b ∈ f.blocks.toList)
    (dst : Option VReg) (args : Array VReg)
    (hSys : Stmt.syscall dst "sol_get_clock_sysvar" args ∈ b.stmts.toList) :
    False :=
  syscallPreservesRodata_clock_false c.optReplay.optProg hRoPos hRoBound f hf b hb dst args hSys
    (c.syscallPreservesRodata 8 hRoBound)

end WitnessW2

#print axioms WitnessW2.invokeSigned_no_FullReplayCertificate
#print axioms WitnessW2.invokeSigned_no_FullCursorReplayCertificate
#print axioms WitnessW2.memset_unconstrained_ptr_no_FullReplayCertificate
#print axioms WitnessW2.nine_supported_syscalls_unmodeled
#print axioms WitnessW2.syscallPreservesRodata_clock_false
#print axioms WitnessW2.rodataWithClock_no_FullCursorReplayCertificate

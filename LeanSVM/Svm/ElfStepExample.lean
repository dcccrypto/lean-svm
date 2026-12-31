import LeanSVM.Svm.ElfCarries
import LeanSVM.Svm.ElfStepBridge
import LeanSVM.Svm.CertDumpHelperTest
import LeanSVM.Compiler.CertKernel
import LeanSVM.Compiler.MeaningTcb
import LeanSVM.Verify.ChainLiveness

/-!
# Promises for the bytes of an ELF, with every premise about the program proved (`lean-svm#173`)

The program is `helperCertFixtureEntry`. The promises are stated and proved about the Lean program: one over a step,
one over a history, and one that says a call goes through. That they hold of the ELF is `elf_carries`, with no further
text about the program.
-/

set_option autoImplicit false

namespace LeanSVM.Svm.ElfStepExample

open LeanSVM LeanSVM.Compiler LeanSVM.Verify LeanSVM.Svm.RealBytesChainProg

/-! ## The promise, about the Lean program -/

/-- A successful instruction passes an account, and account 0 held at least 16 bytes. If it is the only account and
writable, its bytes 8..16 then hold the number that its bytes 0..8 held, plus 10. -/
def AddsTen (step : Chain → TxEntry → Chain → Prop) : Prop :=
  ∀ c metas signers data calls c', step c (.ours metas signers data calls) c' →
    ∃ m rest, metas = m :: rest ∧ 16 ≤ (c.acctOrEmpty m.key).data.size ∧
      (rest = [] → m.isWritable = true →
        byteArrayReadU64 (c'.acctOrEmpty m.key).data 8 = byteArrayReadU64 (c.acctOrEmpty m.key).data 0 + 10)

/-- What a successful run is. -/
private theorem run_eq {s post : SvmState} (run : helperCertFixtureEntry ACC_MEM_LO s = .ok () post) :
    s.readU64 ACC_MEM_LO ≠ 0 ∧ ¬ s.readU64 (ACC_MEM_LO + 88) < 16 ∧
      post = s.writeU64 (ACC_MEM_LO + 104) (helperAddTen (s.readU64 (ACC_MEM_LO + 96))) := by
  by_cases empty : s.readU64 ACC_MEM_LO = 0
  · simp [helperCertFixtureEntry, Bind.bind, SolanaM.bind, rawLoadU64, SolanaM.fail, empty] at run
  by_cases short : s.readU64 (ACC_MEM_LO + 88) < 16
  · simp [helperCertFixtureEntry, Bind.bind, SolanaM.bind, rawLoadU64, SolanaM.fail, empty, short] at run
  · simp [helperCertFixtureEntry, Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, rawLoadU64, rawStoreU64,
      empty, short] at run
    exact ⟨empty, short, run.symm⟩

theorem addsTen (d : Deployment) (program : d.entrypoint = helperCertFixtureEntry) : AddsTen (EntryStep d) := by
  intro c metas signers data calls c' step
  cases step with
  | @ours _ _ _ _ cpi linked returns post policy signed bounds unlinked run recorded =>
    change d.entrypoint ACC_MEM_LO (instrStart c metas signers data d.progId cpi linked returns) = .ok () post at run
    rw [program] at run
    obtain ⟨full, long, done⟩ := run_eq run
    have valid : ValidSerializedInput (instrStart c metas signers data d.progId cpi linked returns) ACC_MEM_LO
        (txAccSpecs c metas signers) (UInt64.ofNat data.size) :=
      Svm.validSerializedInput_of_accMemEq (s1 := serializeTx c metas signers data d.progId) (fun _ _ => rfl)
        (serializeTx_valid_input c metas signers data d.progId bounds.1 bounds.2.1 bounds.2.2)
    have count : metas ≠ [] := by
      intro none
      subst none
      exact full valid.numAccsEq
    obtain ⟨m, rest, rfl⟩ := List.exists_cons_of_ne_nil count
    have first : ((txAccSpecs c (m :: rest) signers)[0]'(by simp [txAccSpecs_length])).isDup = false := rfl
    have slot : accPtr ACC_MEM_LO (txAccSpecs c (m :: rest) signers) 0 = ACC_MEM_LO + 8 := by
      have zero : ∀ l, accOffsetNat l 0 = 0 := fun l => by
        cases l
        all_goals rfl
      unfold accPtr
      rw [zero]
      decide
    have length : (instrStart c (m :: rest) signers data d.progId cpi linked returns).readU64 (ACC_MEM_LO + 88) =
        UInt64.ofNat (c.acctOrEmpty m.key).data.size := by
      have h := ChainLiveness.serializeTx_slot_accDataLen (c := c) (metas := m :: rest) (signers := signers)
        (ix := data) (progId := d.progId) bounds (j := 0) (by simp) first
      rw [slot] at h
      exact h
    have small : (c.acctOrEmpty m.key).data.size < 2 ^ 64 := by
      have := bounds.2.1 m (by simp)
      omega
    have sixteen : 16 ≤ (c.acctOrEmpty m.key).data.size := by
      have h := UInt64.not_lt.mp long
      rw [length, UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small] at h
      exact h
    refine ⟨m, rest, rfl, sixteen, fun only writable => ?_⟩
    subst only
    have old : (instrStart c [m] signers data d.progId cpi linked returns).readU64 (ACC_MEM_LO + 96) =
        byteArrayReadU64 (c.acctOrEmpty m.key).data 0 := by
      have h := serializeTx_slot_readU64 c [m] signers data d.progId bounds (j := 0) (by simp) first 0 (by
        change 0 + 8 ≤ (c.acctOrEmpty m.key).data.size
        omega)
      rw [slot] at h
      exact h
    have entry := commitIx_single_writable c m signers post writable
    have found : (commitIx c [m] signers post).acctOrEmpty m.key =
        readChainAcctFromSlot post m.key (ACC_MEM_LO + 8) (c.acctOrEmpty m.key).executable := by
      rw [slot] at entry
      simp only [Chain.acctOrEmpty] at entry ⊢
      rw [entry]
    rw [found]
    have kept : post.readU64 (ACC_MEM_LO + 8 + ABI.accDataLenOffset) =
        (instrStart c [m] signers data d.progId cpi linked returns).readU64 (ACC_MEM_LO + 88) := by
      rw [done]
      exact SvmState.readU64_writeU64_disjoint _ _ _ _ (by decide) (by decide) (by decide)
    have word := readChainAcctFromSlot_readU64 post m.key (ACC_MEM_LO + 8) (c.acctOrEmpty m.key).executable 8 (by
      rw [kept, length, UInt64.toNat_ofNat', Nat.mod_eq_of_lt small]
      omega) (by decide)
    have at8 : AccountView.dataPtr (ACC_MEM_LO + 8) + UInt64.ofNat 8 = ACC_MEM_LO + 104 := by decide
    rw [word, at8, done, SvmState.readU64_writeU64_same, old]
    rfl

/-! ## The ELF -/

abbrev cert := CertDumpHelperTest.fullCert

namespace Source
noncomputable section
svm_read_back helperCertFixtureEntry
end
end Source

private theorem tcb : StrictElfDischargeCursor.NamedFrontendTcb cert helperCertFixtureEntry :=
  Meaning.namedFrontendTcb_of_correspondence (c := cert)
    (Source.meaningCorrespondenceOrRefuses _ (fun _ _ h => h.1.ptrEq)) Source.neverErr0

theorem certified : CertifiedElf cert.elfBytes helperCertFixtureEntry :=
  certifiedElf_of_noRodata cert helperCertFixtureEntry (by decide +kernel) (by decide +kernel)
    (by decide +kernel) tcb (.inl (by decide +kernel))

theorem carries : ElfCarries cert.elfBytes helperCertFixtureEntry := elf_carries certified

/-- **The promise about a step, for the bytes of the ELF.** -/
theorem elf_addsTen (d : Deployment) (program : d.entrypoint = helperCertFixtureEntry) :
    AddsTen (ElfStep cert.elfBytes d) :=
  fun c metas signers data calls c' step =>
    addsTen d program c metas signers data calls c' (carries.step d program _ _ _ step)

/-! ## A promise over histories -/

/-- After any history that `chains` allows, a step still adds ten. -/
def StillAddsTen (chains : Chain → Prop) (step : Chain → TxEntry → Chain → Prop) : Prop :=
  AddsTen fun c e c' => chains c ∧ step c e c'

theorem stillAddsTen (d : Deployment) (program : d.entrypoint = helperCertFixtureEntry) :
    StillAddsTen (Reached helperCertFixtureEntry d) (EntryStep d) :=
  fun c metas signers data calls c' step => addsTen d program c metas signers data calls c' step.2

theorem elf_stillAddsTen (d : Deployment) (program : d.entrypoint = helperCertFixtureEntry) :
    StillAddsTen (ElfReached cert.elfBytes d) (ElfStep cert.elfBytes d) :=
  fun c metas signers data calls c' step =>
    stillAddsTen d program c metas signers data calls c'
      ⟨carries.reached d program c step.1, carries.step d program _ _ _ step.2⟩

/-! ## A call that goes through, so the promises are not empty -/

private def account : ChainAcct :=
  { key := Pubkey.zero, owner := Pubkey.zero, lamports := 1, data := ByteArray.mk (Array.replicate 16 0),
    executable := false }

private def chain : Chain :=
  { accts := fun k => if k = Pubkey.zero then some account else none
    keysConsistent := fun k a found => by
      split at found
      · next same =>
          cases found
          exact same.symm
      · cases found }

private def metas : List TxAccMeta := [{ key := Pubkey.zero, isWritable := true }]

private def programId : Pubkey := ⟨1, 0, 0, 0⟩

/-- One instruction on one writable account of 16 bytes. -/
def call : Attempt helperCertFixtureEntry 0 1 where
  c := chain
  pid := programId
  sg := []
  ix := ByteArray.mk #[0]
  metas := metas
  cpi := defaultCpiHandler
  linked := []
  returns := fun _ _ => none
  enough := Nat.le_refl 1
  fits := by
    unfold AgaveTxBounds
    decide +kernel
  opcode := by decide +kernel
  policy := defaultCpiHandler_satisfies_cpiPolicyNested _
  unlinked := unlinked_nil

theorem call_ok : call.ok :=
  Attempt.ok_of_check _ (by decide +kernel)

/-- **The call goes through on the bytes of the ELF.** -/
theorem elf_runs : ∃ z, ElfRan cert.elfBytes call.c call.metas call.sg call.ix call.pid call.cpi call.linked
    call.returns z :=
  carries.goesThrough call call_ok defaultCpiHandler_sees_only_the_call

/-- A deployment of the program at the address that `call` names. -/
def deployment : Deployment :=
  .anyone programId helperCertFixtureEntry (fun _ => False) (fun _ => False)

/-- `call` is made on a chain that the bytes can be in, and is a step there: the promises above speak of it. -/
theorem elf_reached_and_steps : ElfReached cert.elfBytes deployment call.c ∧
    ∃ calls c', ElfStep cert.elfBytes deployment call.c (.ours call.metas call.sg call.ix calls) c' := by
  have new : StartsNew programId chain := by
    refine ⟨fun k => ?_, fun k a found => ?_⟩
    · have owner : (chain.acctOrEmpty k).owner = Pubkey.zero := by
        by_cases same : k = Pubkey.zero
        · simp [Chain.acctOrEmpty, chain, account, same]
        · simp [Chain.acctOrEmpty, chain, same]
      rw [owner]
      decide
    · change (if k = Pubkey.zero then some account else none) = some a at found
      split at found
      · cases found
        decide
      · cases found
  obtain ⟨z, ran⟩ := elf_runs
  exact ⟨⟨(show programId ≠ systemProgId by decide), chain, [], new, .nil _⟩, _, _,
    ElfStep.ours (fun k listed => nomatch listed) ran⟩

/-! ## All of it, about the bytes -/

/-- For the ELF `cert.elfBytes`, whose SHA-256 is the one in the certificate: it is certified for the program, the
promises hold of it, and the call goes through on a chain that the ELF can be in. -/
theorem bytes_addsTen :
    CertificateSHA256Chunks.sha256Hex cert.elfBytes = cert.expectedSha256Hex ∧
      CertifiedElf cert.elfBytes helperCertFixtureEntry ∧
      (∀ d : Deployment, d.entrypoint = helperCertFixtureEntry → AddsTen (ElfStep cert.elfBytes d)) ∧
      (∀ d : Deployment, d.entrypoint = helperCertFixtureEntry →
        StillAddsTen (ElfReached cert.elfBytes d) (ElfStep cert.elfBytes d)) ∧
      ElfReached cert.elfBytes deployment call.c ∧
      ∃ calls c', ElfStep cert.elfBytes deployment call.c (.ours call.metas call.sg call.ix calls) c' :=
  ⟨CertificateSHA256Chunks.sha256Hex_eq_of_trace cert.shaTrace cert.hHex, certified, elf_addsTen, elf_stillAddsTen,
    elf_reached_and_steps⟩

end LeanSVM.Svm.ElfStepExample

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Svm.ElfStepExample."

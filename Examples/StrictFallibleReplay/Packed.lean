import Examples.StrictFallibleReplay.Base

namespace Examples.StrictFallibleReplay

open LeanSVM LeanSVM.Compiler LowerSource LowerCertificate LowerABIEndToEnd

def packedStrict : CertifiedCompileResult := strict_fixture packedEntry

def packedBackend : StrictBackend := strict_backend_fixture packedEntry

def packedAssembly : SBPF.AssembledText := strict_assembly_fixture packedEntry

def packedStrictEvidence : LowerEvidence :=
  packedStrict.lowerEvidence?.getD packedResult.2

theorem packed_strict_lower :
    validateLowerProgramABI packedStrictEvidence.monoProg packedStrictEvidence.rodata
      packedStrict.rawProg packedStrictEvidence.lowerCert = true := by
  decide +kernel

theorem packed_strict_machine :
    ProgramEndToEnd.validateMachineProgram packedStrict.optProg packedStrict.entryCert
      packedStrict.helperCerts = true := by
  change ProgramEndToEnd.validateMachineProgram packedBackend.1 packedBackend.2.1
    packedBackend.2.2.1 = true
  cbv

theorem packed_strict_assembly :
    SBPF.assemble packedStrict.insns (if packedStrict.optProg.rodata.size > 0 then 8 else 0)
      packedStrict.optProg.rodata.size = .ok packedAssembly := by
  decide +kernel

theorem packed_strict_readback :
    verifyCertifiedElfBytes packedStrict.elfBytes packedAssembly.bytes
      packedStrict.optProg.rodata = .ok () := by
  decide +kernel

theorem packed_strict_serialized :
    SBPF.emitElf packedStrict.insns packedStrict.optProg.rodata =
      .ok (packedStrict.elfBytes, packedAssembly) := by
  decide +kernel

theorem packed_strict_image :
    CertifiedElf.checkElfImage packedStrict.elfBytes packedStrict.insns packedStrict.optProg.rodata = true := by
  simp only [CertifiedElf.checkElfImage, packed_strict_assembly, packed_strict_readback,
    packed_strict_serialized, beq_self_eq_true]

/-- Independent kernel acceptance of all three strict validation stages. -/
theorem packed_strict_checks :
    validateLowerProgramABI packedStrictEvidence.monoProg packedStrictEvidence.rodata
      packedStrict.rawProg packedStrictEvidence.lowerCert = true ∧
    ProgramEndToEnd.validateMachineProgram packedStrict.optProg packedStrict.entryCert
      packedStrict.helperCerts = true ∧
    CertifiedElf.checkElfImage packedStrict.elfBytes packedStrict.insns packedStrict.optProg.rodata = true :=
  ⟨packed_strict_lower, packed_strict_machine, packed_strict_image⟩

/-- Complete ELF bytes and their SHA-256 identifier are bound together, without digest injectivity. -/
theorem packed_strict_artifact :
    ∃ a : CertifiedAdmissibility.LoadedArtifact, a.elfBytes = packedStrict.elfBytes ∧
      a.sha256Hex = CertifiedAdmissibility.sha256Hex packedStrict.elfBytes ∧
      CertifiedAdmissibility.ArtifactBinding a packedStrict.insns packedStrict.optProg.rodata := by
  obtain ⟨a, he, hb⟩ := CertifiedAdmissibility.artifact_of_certifiedImage
    (CertifiedElf.checkElfImage_sound _ _ _ packed_strict_checks.2.2)
  exact ⟨a, he, hb.1.trans (congrArg CertifiedAdmissibility.sha256Hex he), hb⟩

/-- The canonical SHA-256 sidecar can be issued for the exact strict compiler output. -/
theorem packed_strict_issuance : CertificateArtifact.canIssue packedStrict = true := by
  have he : packedStrict.lowerEvidence? = some packedStrictEvidence := rfl
  have ht : packedStrict.translationValid = true := rfl
  have hf : packedStrict.lowerValid = true ∧ packedStrict.optValid = true ∧
      packedStrict.refinementValid = true := ⟨rfl, rfl, rfl⟩
  have ho : OptimizeProofs.validateOptProgram packedStrict.rawProg packedStrict.optProg
      packedStrict.optCert = true := by decide +kernel
  have hi : packedStrict.insns = CertifiedEmission.certifiedInsns packedStrict.optProg
      packedStrict.entryCert packedStrict.helperCerts := by
    change packedBackend.2.2.2 = CertifiedEmission.certifiedInsns packedBackend.1
      packedBackend.2.1 packedBackend.2.2.1
    cbv
  simp only [CertificateArtifact.canIssue, ht, he, ↓reduceIte, packed_strict_checks.1,
    hf.1, hf.2.1, hf.2.2, packed_strict_checks.2.1,
    CertifiedElf.checkCertifiedImage, packed_strict_checks.2.2, ho]
  change (packedStrict.insns == CertifiedEmission.certifiedInsns packedStrict.optProg
    packedStrict.entryCert packedStrict.helperCerts) = true
  rw [← hi]
  change (packedBackend.2.2.2 == packedBackend.2.2.2) = true
  cbv

theorem packed_strict_sidecar :
    CertificateArtifact.checkCertificate packedStrict (CertificateArtifact.certificateBytes packedStrict) = true :=
  CertificateArtifact.checkCertificate_self _ packed_strict_issuance


/-- Pinned SHA-256 of every byte of the strict ELF, independently reduced in the kernel. -/
theorem packed_strict_sha256 :
    CertifiedAdmissibility.sha256Hex packedStrict.elfBytes =
      "9f4ae597729aeeca20218ed0f2fde1be253f98330ca9d288fff6da4c498232ab" := by
  decide +kernel

end Examples.StrictFallibleReplay

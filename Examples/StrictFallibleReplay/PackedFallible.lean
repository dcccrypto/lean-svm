import Examples.StrictFallibleReplay.Base

namespace Examples.StrictFallibleReplay

open LeanSVM LeanSVM.Compiler LowerSource LowerCertificate LowerABIEndToEnd

def zeroArgFallibleResult : Program × LowerEvidence := strict_fallible_fixture zeroArgFallibleEntry

theorem zero_arg_fallible_accepted :
    validateLowerProgramABI zeroArgFallibleResult.2.monoProg zeroArgFallibleResult.2.rodata
      zeroArgFallibleResult.1 zeroArgFallibleResult.2.lowerCert = true := by decide +kernel

theorem zero_arg_fallible_shape :
    zeroArgFallibleResult.2.lowerCert.nodes.toList.any (fun n =>
      n.rule == .helperCall && n.succs.length == 3) = true := by decide +kernel

theorem packed_fallible_accepted :
    validateLowerProgramABI packedFallibleResult.2.monoProg packedFallibleResult.2.rodata
      packedFallibleResult.1 packedFallibleResult.2.lowerCert = true := by decide +kernel

theorem packed_fallible_rules :
    packedFallibleResult.2.lowerCert.nodes.toList.any (fun n =>
      n.rule == .argPack && n.succs.length == 3) = true ∧
      packedFallibleResult.2.lowerCert.nodes.toList.any (fun n => n.rule == .fallibleRet) = true := by decide +kernel

def packedFallibleStrict : CertifiedCompileResult := strict_fixture packedFallibleEntry

def packedFallibleBackend : StrictBackend := strict_backend_fixture packedFallibleEntry

def packedFallibleAssembly : SBPF.AssembledText := strict_assembly_fixture packedFallibleEntry

def packedFallibleStrictEvidence : LowerEvidence :=
  packedFallibleStrict.lowerEvidence?.getD packedFallibleResult.2

theorem packedFallible_strict_lower :
    validateLowerProgramABI packedFallibleStrictEvidence.monoProg packedFallibleStrictEvidence.rodata
      packedFallibleStrict.rawProg packedFallibleStrictEvidence.lowerCert = true := by
  decide +kernel

theorem packedFallible_strict_machine :
    ProgramEndToEnd.validateMachineProgram packedFallibleStrict.optProg packedFallibleStrict.entryCert
      packedFallibleStrict.helperCerts = true := by
  change ProgramEndToEnd.validateMachineProgram packedFallibleBackend.1 packedFallibleBackend.2.1
    packedFallibleBackend.2.2.1 = true
  cbv

theorem packedFallible_strict_assembly :
    SBPF.assemble packedFallibleStrict.insns (if packedFallibleStrict.optProg.rodata.size > 0 then 8 else 0)
      packedFallibleStrict.optProg.rodata.size = .ok packedFallibleAssembly := by
  decide +kernel

end Examples.StrictFallibleReplay

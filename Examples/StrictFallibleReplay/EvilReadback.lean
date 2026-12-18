import Examples.StrictFallibleReplay.Evil

namespace Examples.StrictFallibleReplay

open LeanSVM LeanSVM.Compiler LowerSource LowerCertificate LowerABIEndToEnd

theorem evil_strict_readback :
    verifyCertifiedElfBytes evilStrict.elfBytes evilAssembly.bytes
      evilStrict.optProg.rodata = .ok () := by
  decide +kernel

end Examples.StrictFallibleReplay

/-
  Witness W4: Concrete repro showing `lean-svm#86` (long-branch relaxation > 32,767 sBPF slots)
  was ONLY wired into uncertified `Driver.lean:88` and `CodeGen.lean:526,539` — NOT into
  `CertifyBase.lean:273-286` (`certifyLoweredProgram`, called by `compileEntrypointCertified`,
  `compileEntrypointCertifiedStrict`, and `lean-svm build --certify`).

  On an identical valid `SbfIR.Program` whose early error-branch skips > 32,767 sBPF slots:
  1. Uncertified backend (`generateFuncCodeWithAlloc` -> `peepholeOptimize` -> `relaxLongBranches` -> `emitElf`):
     SUCCEEDS and passes `validateSbpfProgram` + `SBPF.assemble` + `RequisiteVerifier.verifyProgram`.
  2. Certified backend (`CertifyBase.certifyLoweredProgram`, used by `--certify`):
     FAILS in `SBPF.emitElf` with `branch offset out of Int16 range`.
-/
import LeanSVM.Compiler.Driver
import LeanSVM.Compiler.CertifyBase
import LeanSVM.SBPF.LongBranch
import LeanSVM.SBPF.RequisiteVerifier

set_option autoImplicit false

namespace WitnessW4

open LeanSVM LeanSVM.SBPF LeanSVM.Compiler
open LeanSVM.Compiler.OptimizeProofs LeanSVM.Compiler.ProgramRefinement

/-- Build a valid `SbfIR.Program` matching `#86`'s exact shape:
    `bb0`: early guard branching to `bb2` (error exit) over `bb1`, which performs `n`
    distinct memory stores (`storeImm .b8 v0 (8*k) 1`) so optimizer cannot fold them away,
    pushing `bb0 -> bb2` past 32,767 sBPF slots (`2 * n > 32767` for `n = 17000`). -/
def makeLongBranchProg (n : Nat) : Program :=
  let stmts : Array Stmt :=
    Array.ofFn (n := n) fun i =>
      .storeImm .b8 0 (Int16.ofInt ((i.val % 4000) * 8)) (Int32.ofInt (i.val % 127 + 1))
  { entry :=
      { name := "LongBranchCertifyRepro.entrypoint"
      , labelPrefix := ""
      , isEntry := true
      , params := #[0]
      , stackAllocBytes := 0
      , nextVReg := 4
      , blocks :=
          #[ { id := 0, params := #[],
               stmts := #[.load .b8 1 0 0],
               term := .brCmpImm .ne 1 12345 1 #[] 2 #[] }
           , { id := 1, params := #[],
               stmts := stmts ++ #[.constImm 2 0],
               term := .ret 2 }
           , { id := 2, params := #[],
               stmts := #[.constImm 3 1000],
               term := .ret 3 } ] }
  , helpers := #[]
  , rodata := .empty }

#eval show IO Unit from do
  let prog := makeLongBranchProg 33000
  -- 1. Uncertified Driver path (Driver.lean:72-95): optimize -> regalloc -> peephole -> relaxLongBranches -> emitElf
  let (optProg, _) := optimizeProgramWithCert prog
  let entryCert := buildFuncCert optProg.entry
  let rawInsns := generateFuncCodeWithAlloc optProg.entry entryCert.alloc
  let relaxed := SBPF.relaxLongBranches (SBPF.peepholeOptimize rawInsns)
  IO.println s!"rawInsns={rawInsns.size}, rawAllInRange={LongBranch.allBranchesInRange rawInsns}, relaxedAllInRange={LongBranch.allBranchesInRange relaxed}"
  match SBPF.emitElf relaxed optProg.rodata with
  | .error e => IO.println s!"UNCERTIFIED Driver path FAILED unexpectedly: {e}"
  | .ok (elf, asm) =>
    let verif := match RequisiteVerifier.verifyProgram asm.bytes with | .ok _ => "VERIF_OK" | .error e => s!"VERIF_ERR:{repr e}"
    IO.println s!"UNCERTIFIED Driver path SUCCEEDED: insns={asm.insnCount}, elfBytes={elf.size}, {verif}"
  -- 2. Certified --certify path (CertifyBase.certifyLoweredProgram)
  match certifyLoweredProgram `LongBranchCertifyRepro.entrypoint prog with
  | .error e => IO.println s!"CERTIFIED --certify path FAILED: {e}"
  | .ok res => IO.println s!"CERTIFIED --certify path SUCCEEDED: insns={res.insnCount}, elfBytes={res.elfBytes.size}"

end WitnessW4

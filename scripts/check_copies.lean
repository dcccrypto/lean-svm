/- `leanchecker --fresh` replays one declaration per name. Two modules that do not import each other can hold
   a theorem of the same name (the import compares the statements, not the proofs), so the replay passes over
   all proofs of it but one. This gives each of the others to the kernel. `check-kernel.sh` runs it on the
   module that it replayed. -/
import Lean
open Lean

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  withImportModules #[{ module := args.head!.toName }] {} fun env => do
    let mut checked := 0
    for data in env.header.moduleData, mod in env.header.moduleNames do
      for n in data.constNames, ci in data.constants do
        let .thmInfo t := ci | continue
        if let some (.thmInfo won) := env.constants.map₁[n]? then
          if t.value == won.value then continue
        if let .error e := env.toKernelEnv.addDeclCore 0 0 (.thmDecl { t with name := n ++ `copy }) none then
          throw <| .userError s!"kernel rejects {n} of {mod}: {← (e.toMessageData {}).toString}"
        checked := checked + 1
    IO.println s!"{checked} other proofs of theorem names checked"

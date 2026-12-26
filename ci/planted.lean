/- One wrong instruction at a time in the lowered program; the certifier must refuse each.
   lake env lean --run ci/planted.lean <Module> <entry> -/
import LeanSVM.Compiler.LowerTrace
import LeanSVM.Compiler.Lower
open Lean LeanSVM.Compiler LeanSVM

def stmtFaults : Stmt → List (String × Stmt)
  | .binOp .div64 d a b => [("div64 -> mod64", .binOp .mod64 d a b), ("div64 operands swapped", .binOp .div64 d b a)]
  | .binOp .mod64 d a b => [("mod64 -> div64", .binOp .div64 d a b), ("mod64 operands swapped", .binOp .mod64 d b a)]
  | .binOp .div32 d a b => [("div32 -> mod32", .binOp .mod32 d a b), ("div32 operands swapped", .binOp .div32 d b a)]
  | .binOp .mod32 d a b => [("mod32 -> div32", .binOp .div32 d a b), ("mod32 operands swapped", .binOp .mod32 d b a)]
  | .binImm .div64 d a i => [("div64 by a wrong literal", .binImm .div64 d a (i + 1))]
  | .binImm .mod64 d a i => [("mod64 by a wrong literal", .binImm .mod64 d a (i + 1))]
  | .binImm .and64 d a _ => [("mask left out", .mov d a)]
  | .constImm d 0xFFFFFFFF => [("32-bit mask replaced by all ones", .constImm d 0xFFFFFFFFFFFFFFFF)]
  | .constImm d 0 => [("zero result replaced by one", .constImm d 1)]
  | _ => []

def swap2 (a : Array VReg) : Option (Array VReg) :=
  if a.size ≥ 2 && a[0]! != a[1]! then some ((a.set! 0 a[1]!).set! 1 a[0]!) else none

def termFaults : LeanSVM.Compiler.Term → List (String × LeanSVM.Compiler.Term)
  | .brCmpImm op l i t ta e ea =>
    [("test inverted", .brCmpImm op l i e ea t ta), ("test against a wrong literal", .brCmpImm op l (i + 1) t ta e ea)]
  | .brCmp op l r t ta e ea => [("test inverted", .brCmp op l r e ea t ta)]
  | .br c t ta e ea => [("test inverted", .br c e ea t ta)]
  | .jmp t a => (swap2 a).toList.map fun a' => ("block arguments swapped", .jmp t a')
  | _ => []

def blockFaults (b : Block) : List (String × Block) :=
  ((List.range b.stmts.size).flatMap fun i =>
    (stmtFaults b.stmts[i]!).map fun (n, s) => (n, { b with stmts := b.stmts.set! i s })) ++
  (termFaults b.term).map fun (n, t) => (n, { b with term := t })

/-- Blocks that some path from the entry block leads to. A fault anywhere else changes nothing. -/
def reachable (f : Func) : List BlockId := Id.run do
  let mut seen := [0]
  for _ in [0:f.blocks.size + 1] do
    for b in f.blocks do
      if seen.contains b.id then
        for t in b.term.succs do
          if !seen.contains t then seen := t :: seen
  return seen

def faults (p : Program) (live : Bool) : List (String × Program) :=
  ((List.range p.entry.blocks.size).filter fun i =>
      (reachable p.entry).contains p.entry.blocks[i]!.id == live).flatMap fun i =>
    (blockFaults p.entry.blocks[i]!).map fun (n, b) =>
      (s!"block {i}: {n}", { p with entry := { p.entry with blocks := p.entry.blocks.set! i b } })

unsafe def main (args : List String) : IO UInt32 := do
  let [m, e] := args | throw (.userError "usage: planted <Module> <entry>")
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := m.toName }] {} (loadExts := true)
  let p ← IO.ofExcept (lowerEntrypoint env e.toName)
  let ev ← IO.ofExcept (LowerTrace.emit env e.toName p)
  IO.println s!"{e}: the compiler's own output is accepted"
  let mut accepted := 0
  let fs := faults p true
  for (n, q) in fs do
    -- the certificate of the right program, then a fresh search on the wrong one
    let old := LowerStackCell.validateCell ev.monoProg ev.rodata q ev.lowerCert
    let new := (LowerTrace.emit env e.toName q).toOption.isSome
    if old || new then
      accepted := accepted + 1
      IO.println s!"ACCEPTED {n}"
    else IO.println s!"refused  {n}"
  let live := reachable p.entry
  IO.println s!"{e}: blocks that nothing leads to: {(p.entry.blocks.toList.map (·.id)).filter (!live.contains ·)}, \
    {(faults p false).length} faults there not counted"
  IO.println s!"{e}: {fs.length} planted faults, {accepted} accepted"
  return if accepted == 0 then 0 else 1

import Lean
/-
`extendJoinPointContext` (Lean/Compiler/LCNF/JoinPoints.lean) appends join point parameters in the order of
`fvarMap[...]!.toArray`, a `Std.HashMap` keyed by `FVarId`. So the order depends on the numbers in the ids.
The first `if` makes the rest of the function a join point, the pass extends only join points inside one.
Below, the same definition is compiled several times. Before each one, one more id is used up.
The parameter order of the join point differs, although the source is the same.
-/
open Lean Lean.Compiler.LCNF

run_cmd for _ in [0:0] do Lean.Elab.Command.liftCoreM (discard (Lean.mkFreshId : CoreM Name))

namespace T0
def f (a b c d e f g h : Nat) (p q r : Bool) : IO Unit := do
  if r then IO.println "first" else IO.println "second"
  let a' := a * 3; let b' := b * 5; let c' := c * 7; let d' := d * 11
  let e' := e * 13; let f' := f * 17; let g' := g * 19; let h' := h * 23
  let mut x := 0
  if p then
    x := a' + 1
    if q then IO.println "one" else IO.println "two"
    IO.println s!"{a'} {b'} {c'} {d'} {e'} {f'} {g'} {h'}"
  else
    IO.println "three"
  IO.println s!"{x} {h'} {g'} {f'} {e'} {d'} {c'} {b'} {a'}"
  IO.println s!"{a'} {x}"
end T0

run_cmd for _ in [0:1] do Lean.Elab.Command.liftCoreM (discard (Lean.mkFreshId : CoreM Name))

namespace T1
def f (a b c d e f g h : Nat) (p q r : Bool) : IO Unit := do
  if r then IO.println "first" else IO.println "second"
  let a' := a * 3; let b' := b * 5; let c' := c * 7; let d' := d * 11
  let e' := e * 13; let f' := f * 17; let g' := g * 19; let h' := h * 23
  let mut x := 0
  if p then
    x := a' + 1
    if q then IO.println "one" else IO.println "two"
    IO.println s!"{a'} {b'} {c'} {d'} {e'} {f'} {g'} {h'}"
  else
    IO.println "three"
  IO.println s!"{x} {h'} {g'} {f'} {e'} {d'} {c'} {b'} {a'}"
  IO.println s!"{a'} {x}"
end T1

run_cmd for _ in [0:2] do Lean.Elab.Command.liftCoreM (discard (Lean.mkFreshId : CoreM Name))

namespace T2
def f (a b c d e f g h : Nat) (p q r : Bool) : IO Unit := do
  if r then IO.println "first" else IO.println "second"
  let a' := a * 3; let b' := b * 5; let c' := c * 7; let d' := d * 11
  let e' := e * 13; let f' := f * 17; let g' := g * 19; let h' := h * 23
  let mut x := 0
  if p then
    x := a' + 1
    if q then IO.println "one" else IO.println "two"
    IO.println s!"{a'} {b'} {c'} {d'} {e'} {f'} {g'} {h'}"
  else
    IO.println "three"
  IO.println s!"{x} {h'} {g'} {f'} {e'} {d'} {c'} {b'} {a'}"
  IO.println s!"{a'} {x}"
end T2

run_cmd for _ in [0:3] do Lean.Elab.Command.liftCoreM (discard (Lean.mkFreshId : CoreM Name))

namespace T3
def f (a b c d e f g h : Nat) (p q r : Bool) : IO Unit := do
  if r then IO.println "first" else IO.println "second"
  let a' := a * 3; let b' := b * 5; let c' := c * 7; let d' := d * 11
  let e' := e * 13; let f' := f * 17; let g' := g * 19; let h' := h * 23
  let mut x := 0
  if p then
    x := a' + 1
    if q then IO.println "one" else IO.println "two"
    IO.println s!"{a'} {b'} {c'} {d'} {e'} {f'} {g'} {h'}"
  else
    IO.println "three"
  IO.println s!"{x} {h'} {g'} {f'} {e'} {d'} {c'} {b'} {a'}"
  IO.println s!"{a'} {x}"
end T3

/-- The final mono code, without the name of the definition. -/
def code (n : Name) : CoreM String := do
  let some d := getDeclCore? (← getEnv) monoExt n | throwError "no code for {n}"
  return (toString (← ppDecl' d .mono)).replace (toString n) "f"

#eval show CoreM Unit from do
  let codes ← [``T0.f, ``T1.f, ``T2.f, ``T3.f].mapM code
  IO.println s!"different versions of the same definition: {codes.eraseDups.length} of {codes.length}"
  for c in codes do
    IO.println "----"
    for l in c.splitOn "\n" do
      if (l.splitOn "jp ").length > 1 || (l.splitOn "goto ").length > 1 then IO.println l

import Lean
import LeanSVM.Compiler.CertifyBase
import Scan
open Lean LeanSVM LeanSVM.Compiler LeanSVM.Compiler.SpillReachability

def succs (b : Block) : List BlockId := match b.term with
  | .jmp t _ => [t] | .br _ t _ e _ => [t, e] | .brCmp _ _ _ t _ e _ => [t, e] | .brCmpImm _ _ _ t _ e _ => [t, e] | _ => []
/-- blocks on some cycle (reach self within n steps) -/
def onCycle (f : Func) (bid : BlockId) : Bool := Id.run do
  let bs := f.blocks.toList
  let next (x : BlockId) : List BlockId := match bs.find? (·.id == x) with | some b => succs b | none => []
  let mut frontier := next bid
  let mut seen : List BlockId := []
  for _ in List.range (bs.length + 1) do
    if frontier.contains bid then return true
    let nf := (frontier.flatMap next).filter (fun x => !seen.contains x)
    seen := seen ++ frontier
    frontier := nf.eraseDups
  return false

#eval show MetaM Unit from do
  let env ← getEnv
  for (name, decl) in targets do
    match compileEntrypointCertifiedCore env decl false with
    | .error e => IO.println s!"{name}: ERR {e}"
    | .ok res =>
      let p := res.optProg
      let strideFns := p.helpers.toList.filter isStride |>.map (·.labelPrefix)
      let mut funcs : List (String × Func × Bool) := [("entry", p.entry, true)]
      for i in List.range p.helpers.size do
        let h := p.helpers[i]!
        funcs := funcs ++ [(h.labelPrefix, h, !(depthsOfNode p 63 (i+1)).isEmpty)]
      let mut out : List String := []
      for (n, f, r) in funcs do
        for b in f.blocks do
          let calls := b.stmts.toList.filterMap (fun s => match s with | .call _ l _ => if strideFns.contains l then some l else none | _ => none)
          if !calls.isEmpty && onCycle f b.id then
            out := out ++ [s!"{n}(reach={r},sys={(syscalls f).length}):bb{b.id} calls {calls} in a loop"]
      IO.println s!"{name}: strideFns={strideFns} loopCalls={out.take 4} (total {out.length})"

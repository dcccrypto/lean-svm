import Lean
import LeanSVM.Compiler.CertifyBase
import Walk2G
import Percolator.EvilMatcher
import Percolator.Matcher
import Percolator.LimitMatcher
import Percolator.GovernanceModule
import Percolator.OracleAdapter
import Percolator.EwmaOracle
import Percolator.InsuranceModule
import Percolator.OracleAmmMatcher
import Percolator.RewardModule
import Percolator.IncentivesModule
import Percolator.PercolatorVault
import Percolator.Core.Dispatch
open Lean LeanSVM LeanSVM.Compiler LeanSVM.Compiler.SpillReachability Walk2G

def targets : List (String × Name) := [
  ("evilMatcher", `Percolator.EvilMatcher.entrypoint), ("matcher", `Percolator.Matcher.entrypoint),
  ("limitMatcher", `Percolator.LimitMatcher.entrypoint), ("governanceModule", `Percolator.GovernanceModule.entrypoint),
  ("oracleAdapter", `Percolator.OracleAdapter.entrypoint), ("ewmaOracle", `Percolator.EwmaOracle.entrypoint),
  ("insuranceModule", `Percolator.InsuranceModule.entrypoint), ("oracleAmmMatcher", `Percolator.OracleAmmMatcher.entrypoint),
  ("rewardModule", `Percolator.RewardModule.entrypoint), ("incentivesModule", `Percolator.IncentivesModule.entrypoint),
  ("percolatorVault", `Percolator.PercolatorVault.entrypoint), ("core", `Percolator.Core.entrypoint)]

def stmtsOf (f : Func) : List Stmt := f.blocks.toList.flatMap (·.stmts.toList)
/-- a function that steps the serialized-input cursor by the account stride `(len + 10343) & -8` -/
def isStride (f : Func) : Bool := (stmtsOf f).any (fun s => match s with | .binImm .add64 _ _ i => i == 10343 | _ => false) &&
  (stmtsOf f).any (fun s => match s with | .binImm .and64 _ _ i => i == -8 | _ => false)
def syscalls (f : Func) : List String := (stmtsOf f).filterMap (fun s => match s with | .syscall _ sym _ => some sym | _ => none)
def succs (b : Block) : List BlockId := match b.term with
  | .jmp t _ => [t] | .br _ t _ e _ => [t, e] | .brCmp _ _ _ t _ e _ => [t, e] | .brCmpImm _ _ _ t _ e _ => [t, e] | _ => []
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
      let mut funcs : List (String × Nat × Func × Bool) := [("entry", 0, p.entry, true)]
      for i in List.range p.helpers.size do
        let h := p.helpers[i]!
        funcs := funcs ++ [(h.labelPrefix, i+1, h, !(depthsOfNode p 63 (i+1)).isEmpty)]
      let reach := funcs.filter (·.2.2.2)
      let nsys := (reach.flatMap (fun (_, _, f, _) => syscalls f)).length
      let stride := reach.filter (fun (_, _, f, _) => isStride f)
      let strideInfo := stride.map (fun (n, u, f, _) => s!"{n}[u={u},HasLoopB={HasLoopB f},selfLoop={f.blocks.toList.any (fun b => onCycle f b.id)}]")
      let strideNames := stride.map (·.1)
      let mut loopCalls : List String := []
      for (n, u, f, _) in reach do
        for b in f.blocks do
          let calls := b.stmts.toList.filterMap (fun s => match s with | .call _ l _ => if strideNames.contains l then some l else none | _ => none)
          if !calls.isEmpty && onCycle f b.id then
            loopCalls := loopCalls ++ [s!"{n}(u={u}):bb{b.id}->{calls}"]
      let entryStride := isStride p.entry
      IO.println s!"{name}: funcs={funcs.length} reachSyscalls={nsys} strideInEntry={entryStride} strideFns={strideInfo} stepCallLoops={loopCalls.take 3} (total {loopCalls.length})"

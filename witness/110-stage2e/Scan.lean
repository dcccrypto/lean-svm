import Lean
import LeanSVM.Compiler.CertifyBase
import StrideWalk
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
open Lean LeanSVM LeanSVM.Compiler LeanSVM.Compiler.SpillReachability StrideWalk

def targets : List (String × Name) := [
  ("evilMatcher", `Percolator.EvilMatcher.entrypoint), ("matcher", `Percolator.Matcher.entrypoint),
  ("limitMatcher", `Percolator.LimitMatcher.entrypoint), ("governanceModule", `Percolator.GovernanceModule.entrypoint),
  ("oracleAdapter", `Percolator.OracleAdapter.entrypoint), ("ewmaOracle", `Percolator.EwmaOracle.entrypoint),
  ("insuranceModule", `Percolator.InsuranceModule.entrypoint), ("oracleAmmMatcher", `Percolator.OracleAmmMatcher.entrypoint),
  ("rewardModule", `Percolator.RewardModule.entrypoint), ("incentivesModule", `Percolator.IncentivesModule.entrypoint),
  ("percolatorVault", `Percolator.PercolatorVault.entrypoint), ("core", `Percolator.Core.entrypoint)]

def stmtsOf (f : Func) : List Stmt := f.blocks.toList.flatMap (·.stmts.toList)
def isStride (f : Func) : Bool := (stmtsOf f).any (fun s => match s with | .binImm .add64 _ _ i => i == 10343 | _ => false) &&
  (stmtsOf f).any (fun s => match s with | .binImm .and64 _ _ i => i == -8 | _ => false)
def nDecAdd (f : Func) : Nat := (stmtsOf f).countP (fun s => match s with | .binImm .add64 _ _ i => i == -1 | _ => false)
def nDecSub (f : Func) : Nat := (stmtsOf f).countP (fun s => match s with | .binImm .sub64 _ _ i => i == 1 | _ => false)
def syscalls (f : Func) : List String := (stmtsOf f).filterMap (fun s => match s with | .syscall _ sym _ => some sym | _ => none)

#eval show MetaM Unit from do
  let env ← getEnv
  for (name, decl) in targets do
    match compileEntrypointCertifiedCore env decl false with
    | .error e => IO.println s!"{name}: ERR {e}"
    | .ok res =>
      let p := res.optProg
      let mut funcs : List (String × Func × Bool) := [("entry", p.entry, true)]
      for i in List.range p.helpers.size do
        let h := p.helpers[i]!
        funcs := funcs ++ [(h.labelPrefix, h, !(depthsOfNode p 63 (i+1)).isEmpty)]
      let reach := funcs.filter (·.2.2)
      let sys := reach.flatMap (fun (_, f, _) => syscalls f)
      let symset := sys.eraseDups
      let loops := reach.filter (fun (_, f, _) => isStride f)
      let loopInfo := loops.map (fun (n, f, _) => s!"{n}[exactHasLoop={HasLoopB f},decAdd-1={nDecAdd f},decSub1={nDecSub f},syscalls={(syscalls f).length}]")
      IO.println s!"{name}: funcs={funcs.length} reachable={reach.length} reachableSyscallStmts={sys.length} syms={symset} strideFuncs={loopInfo}"

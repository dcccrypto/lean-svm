import Lean
import LeanSVM.Compiler.CertifyBase
import Stride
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
open Lean LeanSVM LeanSVM.Compiler LeanSVM.Compiler.SpillReachability StrideHead

def targets : List (String × Name) := [
  ("evilMatcher", `Percolator.EvilMatcher.entrypoint), ("matcher", `Percolator.Matcher.entrypoint),
  ("limitMatcher", `Percolator.LimitMatcher.entrypoint), ("governanceModule", `Percolator.GovernanceModule.entrypoint),
  ("oracleAdapter", `Percolator.OracleAdapter.entrypoint), ("ewmaOracle", `Percolator.EwmaOracle.entrypoint),
  ("insuranceModule", `Percolator.InsuranceModule.entrypoint), ("oracleAmmMatcher", `Percolator.OracleAmmMatcher.entrypoint),
  ("rewardModule", `Percolator.RewardModule.entrypoint), ("incentivesModule", `Percolator.IncentivesModule.entrypoint),
  ("percolatorVault", `Percolator.PercolatorVault.entrypoint), ("core", `Percolator.Core.entrypoint)]

#eval show MetaM Unit from do
  let env ← getEnv
  for (name, decl) in targets do
    match compileEntrypointCertifiedCore env decl false with
    | .error e => IO.println s!"{name}: ERR {e}"
    | .ok res =>
      let p := res.optProg
      let entryLoop := HasLoopB p.entry
      let mut hits : List String := []
      for i in List.range p.helpers.size do
        let h := p.helpers[i]!
        if HasLoopB h then
          hits := hits ++ [s!"{h.labelPrefix}(reachable={!(depthsOfNode p 63 (i+1)).isEmpty})"]
      IO.println s!"{name}: helpers={p.helpers.size} entryHasLoop={entryLoop} helpersWithLoop={hits}"

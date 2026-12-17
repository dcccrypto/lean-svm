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
open Lean LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.SpillReachability LeanSVM.Compiler.RuntimeFrameSafety
  LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramBlockRefinement LeanSVM.Compiler.SpillTransfer

def targets : List (String × Name) := [
  ("evilMatcher", `Percolator.EvilMatcher.entrypoint), ("matcher", `Percolator.Matcher.entrypoint),
  ("limitMatcher", `Percolator.LimitMatcher.entrypoint), ("governanceModule", `Percolator.GovernanceModule.entrypoint),
  ("oracleAdapter", `Percolator.OracleAdapter.entrypoint), ("ewmaOracle", `Percolator.EwmaOracle.entrypoint),
  ("insuranceModule", `Percolator.InsuranceModule.entrypoint), ("oracleAmmMatcher", `Percolator.OracleAmmMatcher.entrypoint)]

def n (sz : MemSize) : Int := (rodataStride sz : Int)

/-- (reads, writes) of own-frame slots, as relative byte intervals `[lo, hi)` -/
def frameAccesses (f : Func) : List (Int × Int) × List (Int × Int) := Id.run do
  let stmts := f.blocks.toList.flatMap (·.stmts.toList)
  let ptrs : List (VReg × Int) := stmts.filterMap fun s => match s with
    | .stackAddr d off => some (d, off.toInt) | _ => none
  let mut rs : List (Int × Int) := []
  let mut ws : List (Int × Int) := []
  for s in stmts do
    match s with
    | .loadStack sz _ o => rs := rs ++ [(o.toInt, o.toInt + n sz)]
    | .storeStack sz o _ | .storeStackImm sz o _ => ws := ws ++ [(o.toInt, o.toInt + n sz)]
    | .load sz _ b o => for (d, off) in ptrs do if d == b then rs := rs ++ [(off + o.toInt, off + o.toInt + n sz)]
    | .store sz b o _ | .storeImm sz b o _ => for (d, off) in ptrs do if d == b then ws := ws ++ [(off + o.toInt, off + o.toInt + n sz)]
    | _ => pure ()
  return (rs, ws)

def overlap (a b : Int × Int) : Bool := !(a.2 ≤ b.1 || b.2 ≤ a.1)

#eval show MetaM Unit from do
  let env ← getEnv
  for (name, decl) in targets do
    match compileEntrypointCertifiedCore env decl false with
    | .error e => IO.println s!"{name}: ERR {e}"
    | .ok res =>
      let p := res.optProg
      let fcert : FrameLayoutCert := { maxDepth := 63, maxFrameBytes := 4096, entryRank := 0, helperRanks := [] }
      let ec := res.entryCert
      let hs := res.helperCerts
      let mut uncov := 0
      let mut coll := 0
      let mut collFns : List String := []
      let nodes := (p.entry :: p.helpers.toList).zipIdx
      for (f, u) in nodes do
        if u > 0 && (depthsOfNode p 63 u).isEmpty then continue
        let (rs, ws) := frameAccesses f
        let spills := allReachSpillIntervalsFor p fcert ec hs u
        for r in rs do
          if !(ws.any (overlap r)) then
            uncov := uncov + 1
            if spills.any (overlap r) then
              coll := coll + 1
              if !(collFns.contains f.labelPrefix) then collFns := collFns ++ [f.labelPrefix]
      IO.println s!"{name}: funcs={nodes.length} uncoveredFrameReads={uncov} collidingWithSomeReachableSpill={coll} inFuncs={collFns.length}"

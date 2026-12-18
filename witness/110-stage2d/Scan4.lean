import Lean
import LeanSVM.Compiler.CertifyBase
import LeanSVM.Compiler.SpillReachability
import Percolator.EvilMatcher
import Percolator.Matcher
import Percolator.LimitMatcher
import Percolator.GovernanceModule
import Percolator.OracleAdapter
import Percolator.EwmaOracle
import Percolator.InsuranceModule
import Percolator.OracleAmmMatcher
import Percolator.Core.Dispatch
import Percolator.PercolatorVault
import Percolator.RewardModule
import Percolator.IncentivesModule
open Lean LeanSVM LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.SpillReachability LeanSVM.Compiler.RuntimeFrameSafety
  LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramBlockRefinement LeanSVM.Compiler.SpillTransfer
/-! Scan3: for every own-frame read with no own-function store that overlaps a reachable function's spill range
    (the N2 sites of Scan2), classify how the buffer was initialised: which syscall (and whether its length is a constant,
    i.e. whether `syscallWriteSpans` gives a span), or which callee (and whether the callee stores through that param). -/
def targets : List (String × Lean.Name) := [
  ("evilMatcher", `Percolator.EvilMatcher.entrypoint), ("matcher", `Percolator.Matcher.entrypoint),
  ("limitMatcher", `Percolator.LimitMatcher.entrypoint), ("governanceModule", `Percolator.GovernanceModule.entrypoint),
  ("oracleAdapter", `Percolator.OracleAdapter.entrypoint), ("ewmaOracle", `Percolator.EwmaOracle.entrypoint),
  ("insuranceModule", `Percolator.InsuranceModule.entrypoint), ("oracleAmmMatcher", `Percolator.OracleAmmMatcher.entrypoint),
  ("core", `Percolator.Core.entrypoint), ("vault", `Percolator.PercolatorVault.entrypoint),
  ("reward", `Percolator.RewardModule.entrypoint), ("incentives", `Percolator.IncentivesModule.entrypoint)]

def n (sz : MemSize) : Int := (rodataStride sz : Int)
def stmtsOf (f : Func) : List Stmt := f.blocks.toList.flatMap (·.stmts.toList)
def ptrsOf (f : Func) : List (VReg × Int) := (stmtsOf f).filterMap fun s => match s with
  | .stackAddr d off => some (d, off.toInt) | _ => none
def constOf (f : Func) (r : VReg) : Option Int := (stmtsOf f).findSome? fun s => match s with
  | .constImm d v => if d == r then some (v.toNat : Int) else none | _ => none

def frameAccesses (f : Func) : List (Int × Int) × List (Int × Int) := Id.run do
  let stmts := stmtsOf f
  let ptrs := ptrsOf f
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

/-- does callee store (directly) through param i (or a mov-copy of it)? -/
def calleeStoresViaParam (g : Func) (i : Nat) : Bool :=
  match g.params[i]? with
  | none => false
  | some pr =>
    let copies := pr :: ((stmtsOf g).filterMap fun s => match s with | .mov d src => if src == pr then some d else none | _ => none)
    (stmtsOf g).any fun s => match s with
      | .store _ b _ _ | .storeImm _ b _ _ => copies.contains b
      | .syscall _ _ args => args.any (copies.contains ·)
      | .call _ _ args => args.any (copies.contains ·)
      | _ => false

def spanSyms : List String := ["sol_memset_", "sol_memcpy_", "sol_memcmp_", "sol_sha256", "sol_keccak256", "sol_blake3", "sol_get_clock_sysvar", "sol_get_rent_sysvar"]

/- For every `sol_get_clock_sysvar` call whose destination is `stackAddr off` in a reachable function, print the 40-byte
    buffer `[off, off+40)`, the depths, and the reachable spill intervals (repo's own `allReachSpillIntervalsFor`) it overlaps:
    any overlap makes `SyscallArgsSafe "sol_get_clock_sysvar"` (`BufferSeparated a.1 40 priv`) false. -/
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
      let nodes := (p.entry :: p.helpers.toList).zipIdx
      let mut nClock := 0
      let mut nBad := 0
      for (f, u) in nodes do
        if u > 0 && (depthsOfNode p 63 u).isEmpty then continue
        let spills := allReachSpillIntervalsFor p fcert ec hs u
        let ptrs := ptrsOf f
        for s in stmtsOf f do
          match s with
          | .syscall _ sym args =>
            if sym == "sol_get_clock_sysvar" || sym == "sol_get_rent_sysvar" || sym == "sol_memcmp_" || sym == "sol_sha256" || sym == "sol_keccak256" || sym == "sol_blake3" then
              let (pi, len) : Nat × Int := if sym == "sol_get_clock_sysvar" then (0, 40) else if sym == "sol_get_rent_sysvar" then (0, 24)
                else if sym == "sol_memcmp_" then (3, 4) else (2, 32)
              match args[pi]? >>= fun r => ptrs.find? (·.1 == r) with
              | some (_, off) =>
                nClock := nClock + 1
                let hit := spills.filter (overlap (off, off + len))
                let own := (nodeCerts ec hs p u).filterMap (frameRelInterval 0)
                let ownHit := own.filter (overlap (off, off + len))
                if !hit.isEmpty then
                  nBad := nBad + 1
                  IO.println s!"{name} {f.labelPrefix} node={u} depths={depthsOfNode p 63 u} {sym} buf=[{off},{off+len}) ownFrameSpillOverlap={ownHit} overlapsReachableSpills={hit}"
              | none => pure ()
          | _ => pure ()
      IO.println s!"## {name}: stack-destination syscall outputs={nClock} overlappingReachableSpill={nBad}"

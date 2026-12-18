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
      let mut tot := 0
      let mut nSites := 0
      for (f, u) in nodes do
        if u > 0 && (depthsOfNode p 63 u).isEmpty then continue
        let (rs, ws) := frameAccesses f
        let spills := allReachSpillIntervalsFor p fcert ec hs u
        let ptrs := ptrsOf f
        for r in rs do
          if !(ws.any (overlap r)) && spills.any (overlap r) then
            nSites := nSites + 1
            -- initialisers: syscalls / calls taking a stackAddr pointer whose slot start is <= r.1 (nearest below)
            let mut inits : List String := []
            for s in stmtsOf f do
              match s with
              | .syscall _ sym args =>
                for i in List.range args.size do
                  match ptrs.find? (·.1 == args[i]!) with
                  | some (_, off) =>
                    if off ≤ r.1 && r.1 - off < 4096 then
                      let lenC := if i == 0 && (sym == "sol_memset_" || sym == "sol_memcpy_") then
                          (match args[2]? >>= constOf f with | some v => s!"len=const {v}" | none => "len=NONCONST") else "-"
                      let cov := spanSyms.contains sym
                      inits := inits ++ [s!"syscall {sym} arg{i} off={off} {lenC} inSpanList={cov}"]
                  | none => pure ()
              | .call _ lbl args =>
                for i in List.range args.size do
                  match ptrs.find? (·.1 == args[i]!) with
                  | some (_, off) =>
                    if off ≤ r.1 && r.1 - off < 4096 then
                      let g? := p.helpers.toList.find? (·.labelPrefix == lbl)
                      let st := match g? with | some g => s!"calleeStoresViaParam={calleeStoresViaParam g i}" | none => "callee?"
                      inits := inits ++ [s!"call {lbl} arg{i} off={off} {st}"]
                  | none => pure ()
              | _ => pure ()
            IO.println s!"{name} {f.labelPrefix} read={r} inits={inits}"
      IO.println s!"## {name}: collidingUncoveredReads={nSites}"

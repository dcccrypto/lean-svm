/-
  LeanSVM.Compiler.RegAlloc
  Register allocation for sBPF (`r1..r9`; `r0` and, in functions that spill, `r5` are scratch) and the
  order of the blocks. Nothing here is trusted: `Validate.checkAllocCert` decides about the result.
  - Exact liveness per block, and from it who is live together with whom (`interference`).
  - Registers by graph colouring. The two ends of a copy become one value where that keeps the graph easy
    to colour (`coalesce`), what costs least on the stack leaves first (`paint`), and then each value takes
    the register that saves most, also from another value that loses less (`improve`).
    A use counts 8 times more in each loop around it, and next to nothing on the way to an error.
  - Copies (block parameters, call arguments, 2-address ALU) count as savings when both ends share a place.
  - Constants with one definition are rebuilt at each use (`Loc.imm`) and take no register.
  - Stack slots are shared by values that are never live together.
  - Blocks are chained so that the jumps between them are the rare ones (`layout`).
-/
import LeanSVM.Compiler.IR
import LeanSVM.SBPF.ISA
import LeanSVM.SBPF.Peephole
import Std.Data.HashMap
import Std.Data.HashSet

namespace LeanSVM.Compiler

/-- Physical allocation location for a virtual register `VReg`. -/
inductive Loc where
  | reg (r : SBPF.Reg)
  | stack (off : Int16) -- negative offset from `r10`, e.g. `-8`, `-16`, ...
  | imm (val : UInt64)  -- rematerialized SSA constant (0 registers, 0 spills!)
  deriving Repr, BEq, Hashable, Inhabited

/-- `Loc`'s derived `==` is equality. Deliberately not an instance, so that no `simp` set gains it
    implicitly. Proof modules opt in with `local instance : LawfulBEq Loc := locLawfulBEq`. -/
theorem locLawfulBEq : LawfulBEq Loc where
  eq_of_beq {a b} h := by
    cases a with
    | reg r1 =>
      cases b with
      | reg r2 => exact congrArg (fun i => Loc.reg ⟨i⟩) (eq_of_beq (α := UInt8) h)
      | stack _ | imm _ => cases h
    | stack o1 =>
      cases b with
      | stack o2 => exact congrArg Loc.stack (eq_of_beq h)
      | reg _ | imm _ => cases h
    | imm v1 =>
      cases b with
      | imm v2 => exact congrArg Loc.imm (eq_of_beq h)
      | reg _ | stack _ => cases h
  rfl {a} := by
    cases a with
    | reg r => exact beq_self_eq_true r.idx
    | stack o => exact beq_self_eq_true o
    | imm v => exact beq_self_eq_true v

/-- Result of register allocation for a function. -/
structure AllocResult where
  locs            : Std.HashMap VReg Loc
  orderedBlocks   : Array Block
  totalStackBytes : Nat -- aligned to 8 bytes (`stackAllocBytes + spillBytes`)
  spillCount      : Nat
  usesScratch     : Bool

/-- Strongly connected component representative of every block reachable from the entry block `0`
    (iterative path-based search, linear in blocks plus edges). A successor missing from `blkMap`
    is a sink with its own component. -/
private def sccRoots (blkMap : Std.HashMap BlockId Block) : Std.HashMap BlockId BlockId := Id.run do
  let mut order : Std.HashMap BlockId Nat := {}
  let mut root : Std.HashMap BlockId BlockId := {}
  let mut openBlks : Array BlockId := #[]
  let mut bounds : Array BlockId := #[]
  let mut work : Array (BlockId × Nat) := #[(0, 0)]
  while !work.isEmpty do
    let (bid, si) := work.back!
    if si == 0 then
      order := order.insert bid order.size
      openBlks := openBlks.push bid
      bounds := bounds.push bid
    let succs := match blkMap.get? bid with
      | some blk => blk.term.succs
      | none => #[]
    if si < succs.size then
      let s := succs[si]!
      work := work.pop.push (bid, si + 1)
      match order.get? s with
      | none => work := work.push (s, 0)
      | some sOrder =>
        if !root.contains s then
          while order.getD bounds.back! 0 > sOrder do
            bounds := bounds.pop
    else
      work := work.pop
      if bounds.back! == bid then
        bounds := bounds.pop
        let mut closing := true
        while closing do
          let member := openBlks.back!
          openBlks := openBlks.pop
          root := root.insert member bid
          closing := member != bid
  return root

/-- Order blocks in loop-friendly RPO so loop bodies stay next to their headers
    and cold error-exit blocks sink to the tail. -/
def orderBlocksRPO (f : Func) : Array Block := Id.run do
  let mut blkMap : Std.HashMap BlockId Block := {}
  for b in f.blocks do blkMap := blkMap.insert b.id b

  let isShortExit (bid : BlockId) : Bool :=
    match blkMap.get? bid with
    | some blk => blk.term.succs.isEmpty
    | none => false

  -- A successor `s` of a visited block `bid` has a path back to `bid` iff both share a component.
  let sccRoot := sccRoots blkMap
  let loopsBack (s bid : BlockId) : Bool := sccRoot.get? s == sccRoot.get? bid

  let mut visited : Std.HashSet BlockId := {}
  let mut postOrder : Array BlockId := #[]
  let mut stack : Array (BlockId × Bool) := #[(0, false)]
  while !stack.isEmpty do
    let (bid, expanded) := stack.back!
    stack := stack.pop
    if expanded then
      postOrder := postOrder.push bid
    else if !visited.contains bid then
      visited := visited.insert bid
      stack := stack.push (bid, true)
      if let some blk := blkMap.get? bid then
        let succs := blk.term.succs
        let orderedSuccs : Array BlockId :=
          if succs.size == 2 then
            let s0 := succs[0]!
            let s1 := succs[1]!
            let s0Loops := loopsBack s0 bid
            let s1Loops := loopsBack s1 bid
            if s1Loops && !s0Loops then #[s1, s0]
            else if s0Loops && !s1Loops then #[s0, s1]
            else if isShortExit s0 && !isShortExit s1 then #[s1, s0]
            else #[s0, s1]
          else succs
        for s in orderedSuccs do
          if !visited.contains s then
            stack := stack.push (s, false)

  let mut rpo : Array Block := Array.emptyWithCapacity postOrder.size
  let mut i := postOrder.size
  while i > 0 do
    i := i - 1
    if let some blk := blkMap.get? postOrder[i]! then
      rpo := rpo.push blk
  return rpo

/-- The registers that carry the arguments of a call, in order. A syscall reads the first five; a
    local call may fill `r6` and `r7` too. The VM saves those two after the argument moves, so a
    call with six or seven arguments overwrites the caller's own `r6` and `r7`. -/
def argRegList : List SBPF.Reg :=
  [SBPF.Reg.r1, SBPF.Reg.r2, SBPF.Reg.r3, SBPF.Reg.r4, SBPF.Reg.r5, SBPF.Reg.r6, SBPF.Reg.r7]

/-- Collect all pure SSA `.constImm` definitions that can be rematerialized directly
    at use sites (zero register pressure, zero stack spills!). -/
private def collectRematConsts (f : Func) : Std.HashMap VReg UInt64 := Id.run do
  let mut defCount : Std.HashMap VReg Nat := {}
  let mut constVals : Std.HashMap VReg UInt64 := {}
  for p in f.params do
    defCount := defCount.insert p (defCount.getD p 0 + 1)
  for blk in f.blocks do
    for bp in blk.params do
      defCount := defCount.insert bp (defCount.getD bp 0 + 1)
    for s in blk.stmts do
      for d in s.defRegs do
        defCount := defCount.insert d (defCount.getD d 0 + 1)
      match s with
      | .constImm d v => constVals := constVals.insert d v
      | _ => pure ()
  let mut remat : Std.HashMap VReg UInt64 := {}
  for (v, val) in constVals.toList do
    if defCount.getD v 0 == 1 then
      remat := remat.insert v val
  return remat

/-- Outgoing `(targetBlockId, edgeArgs)` edges of a terminator. Exact local mirror of
    `Validate.termEdges` (that module imports this one, so it cannot be imported back). -/
private def termEdges (t : Term) : List (BlockId × Array VReg) :=
  match t with
  | .jmp tgt args => [(tgt, args)]
  | .br _ t ta e ea => [(t, ta), (e, ea)]
  | .brCmp _ _ _ t ta e ea => [(t, ta), (e, ea)]
  | .brCmpImm _ _ _ t ta e ea => [(t, ta), (e, ea)]
  | .ret _ | .unreach | .retTagWord _ _ => []

/-- Direct operand uses of a terminator (excluding edge arguments). Exact local mirror of
    `Validate.termDirectUses`. -/
private def termDirectUses (t : Term) : Array VReg :=
  match t with
  | .jmp _ _ => #[]
  | .br c _ _ _ _ => #[c]
  | .brCmp _ l r _ _ _ _ => #[l, r]
  | .brCmpImm _ l _ _ _ _ _ => #[l]
  | .ret v => #[v]
  | .unreach => #[]
  | .retTagWord t w => #[t, w]

/-- `(liveIn, liveOut)` per block, as in `Validate.computeLivenessCert`: edge arguments count as live out. -/
private def blockLiveness (f : Func) (blocks : Array Block) :
    Std.HashMap BlockId (Std.HashSet VReg) × Std.HashMap BlockId (Std.HashSet VReg) := Id.run do
  let mut blkUse : Std.HashMap BlockId (Std.HashSet VReg) := {}
  let mut blkDef : Std.HashMap BlockId (Std.HashSet VReg) := {}
  let mut blkParams : Std.HashMap BlockId (Std.HashSet VReg) := {}
  for blk in blocks do
    let mut ps : Std.HashSet VReg := {}
    let mut defs : Std.HashSet VReg := {}
    let mut uses : Std.HashSet VReg := {}
    for bp in blk.params do
      ps := ps.insert bp
      defs := defs.insert bp
    if blk.id == 0 then
      for fp in f.params do defs := defs.insert fp
    for s in blk.stmts do
      for u in s.usedRegs do
        if !defs.contains u then uses := uses.insert u
      for d in s.defRegs do defs := defs.insert d
    for u in blk.term.usedRegs do
      if !defs.contains u then uses := uses.insert u
    blkParams := blkParams.insert blk.id ps
    blkDef := blkDef.insert blk.id defs
    blkUse := blkUse.insert blk.id uses

  let mut liveIn : Std.HashMap BlockId (Std.HashSet VReg) := {}
  let mut liveOut : Std.HashMap BlockId (Std.HashSet VReg) := {}
  for blk in blocks do
    liveIn := liveIn.insert blk.id (blkUse.getD blk.id {})
    let mut out0 : Std.HashSet VReg := {}
    for (_, args) in termEdges blk.term do
      for a in args do out0 := out0.insert a
    liveOut := liveOut.insert blk.id out0

  let mut changed := true
  while changed do
    changed := false
    let mut bi := blocks.size
    while bi > 0 do
      bi := bi - 1
      let blk := blocks[bi]!
      let mut outSet := liveOut.getD blk.id {}
      for (sid, args) in termEdges blk.term do
        let sIn := liveIn.getD sid {}
        let sPs := blkParams.getD sid {}
        for v in sIn.toList do
          if !sPs.contains v && !outSet.contains v then
            outSet := outSet.insert v
            changed := true
        for a in args do
          if !outSet.contains a then
            outSet := outSet.insert a
            changed := true
      liveOut := liveOut.insert blk.id outSet

      let mut inSet := liveIn.getD blk.id {}
      let bDef := blkDef.getD blk.id {}
      for v in outSet.toList do
        if !bDef.contains v && !inSet.contains v then
          inSet := inSet.insert v
          changed := true
      liveIn := liveIn.insert blk.id inSet

  return (liveIn, liveOut)

/-- True iff the location of `v` is a non-register under `locs` (exact mirror of
    `Validate.isNonRegLoc`: an unallocated `v` takes the `CodeGen.getLoc` `.reg r0` default). -/
private def locIsNonReg (locs : Std.HashMap VReg Loc) (v : VReg) : Bool :=
  match locs.get? v with
  | some (.reg _) => false
  | some (.stack _) | some (.imm _) => true
  | none => false

/-- True iff `CodeGen.emitStmt` reloads the second operand of `s` through scratch `r5` under `locs`
    (exact mirror of `Validate.stmtUsesScratchR5`). -/
private def stmtScratchesR5 (locs : Std.HashMap VReg Loc) (s : Stmt) : Bool :=
  match s with
  | .binOp _ _ _ r => locIsNonReg locs r
  | .cmp _ _ _ r => locIsNonReg locs r
  | .store _ _ _ v => locIsNonReg locs v
  | .rodataLoad _ d _ _ _ => locIsNonReg locs d
  | _ => false

/-- Exact mirror of `Validate.moveUsesMemTmpR5`: does the edge move `(dst, src)` route through
    `memTmp = r5` in `CodeGen.emitSingleLocMove`? -/
private def edgeMoveUsesMemTmp (dst src : Loc) : Bool :=
  match dst, src with
  | .stack _, .stack _ => true
  | .stack _, .imm v => (SBPF.fitsInt32 v).isNone
  | _, _ => false

/-- Does any parallel move of an edge passing `args` to block parameters `params` route through
    `memTmp = r5` under `locs`? -/
private def edgeUsesMemTmp (locs : Std.HashMap VReg Loc) (params args : Array VReg) : Bool :=
  (List.zip params.toList args.toList).any fun (dst, src) =>
    edgeMoveUsesMemTmp (locs.getD dst (.reg SBPF.Reg.r0)) (locs.getD src (.reg SBPF.Reg.r0))

/-- Check whether `CodeGen` will ever use `Reg.r5` as a scratch register for `f` under `locs`
    (any non-register operand in a second-operand `loadVReg _ _ r5` position). -/
def funcUsesScratchR5 (f : Func) (locs : Std.HashMap VReg Loc) : Bool :=
  let blkMap : Std.HashMap BlockId Block := f.blocks.foldl (fun m b => m.insertIfNew b.id b) {}
  f.blocks.any fun blk =>
    (blk.stmts.any fun s => stmtScratchesR5 locs s) ||
    (match blk.term with
     | .brCmp _ _ r _ _ _ _ => locIsNonReg locs r
     | _ => false) ||
    (termEdges blk.term).any fun (tgt, args) =>
      match blkMap.get? tgt with
      | none => false
      | some tb => edgeUsesMemTmp locs tb.params args

/-- What a register is to the allocator: who is live with it, where it may go, and what it costs elsewhere. -/
private structure Graph where
  size : Nat
  nodes : Array VReg
  adj : Array (Array VReg)
  /-- Bit `r` is set if register `r` may hold it. -/
  mask : Array Nat
  /-- Instructions added if it lies on the stack, weighted. -/
  cost : Array Nat
  /-- Registers it is copied from or to, weighted. -/
  aff : Array (Array (VReg × Nat))
  /-- Physical registers it is copied from or to, weighted. -/
  pref : Array (Array (Nat × Nat))

/-- Blocks from which every path ends in an error: a non-zero constant is returned, or nothing. -/
private def coldBlocks (blocks : Array Block) (blkMap : Std.HashMap BlockId Block)
    (consts : Std.HashMap VReg UInt64) : Std.HashSet BlockId := Id.run do
  let bad (v : VReg) : Bool := (consts.get? v).any (· != 0)
  let mut cold : Std.HashSet BlockId := {}
  let mut changed := true
  while changed do
    changed := false
    for blk in blocks.reverse do
      if !cold.contains blk.id then
        let edgeCold (t : BlockId) (args : Array VReg) : Bool :=
          cold.contains t || match blkMap.get? t with
            | some tb => match tb.term with
              | .ret v => tb.stmts.isEmpty && tb.params.size == 1 && tb.params[0]! == v && args.any bad
              | _ => false
            | none => false
        let c := match blk.term with
          | .ret v => bad v
          | .unreach => true
          | .retTagWord _ _ => false
          | t => (termEdges t).all fun (t, a) => edgeCold t a
        if c then
          cold := cold.insert blk.id
          changed := true
  return cold

/-- How often a block runs, roughly: 8 times more in each loop around it, and errors never. -/
private def blockWeights (blocks : Array Block) (blkMap : Std.HashMap BlockId Block)
    (consts : Std.HashMap VReg UInt64) : Std.HashMap BlockId Nat := Id.run do
  let cold := coldBlocks blocks blkMap consts
  let mut idx : Std.HashMap BlockId Nat := {}
  let mut preds : Std.HashMap BlockId (Array BlockId) := {}
  for i in [0:blocks.size] do
    idx := idx.insert blocks[i]!.id i
    for s in blocks[i]!.term.succs do
      preds := preds.insert s ((preds.getD s #[]).push blocks[i]!.id)
  let mut bodies : Std.HashMap BlockId (Std.HashSet BlockId) := {}
  for blk in blocks do
    for h in blk.term.succs do
      if idx.getD h 0 ≤ idx.getD blk.id 0 then
        let mut body := (bodies.getD h {}).insert h
        let mut work := #[blk.id]
        while !work.isEmpty do
          let b := work.back!
          work := work.pop
          if !body.contains b then
            body := body.insert b
            work := work ++ preds.getD b #[]
        bodies := bodies.insert h body
  let mut out : Std.HashMap BlockId Nat := {}
  for blk in blocks do
    let depth := bodies.fold (init := 0) fun n _ body => if body.contains blk.id then n + 1 else n
    out := out.insert blk.id (if cold.contains blk.id then 1 else 32 * 8 ^ min depth 4)
  return out

/-- The pairs that are live together, once each, and per value the others. -/
private structure Clashes where
  size : Nat
  seen : Std.HashSet Nat := {}
  adj : Array (Array VReg)

private def Clashes.add (c : Clashes) (a b : VReg) : Clashes :=
  let key := min a b * c.size + max a b
  if a == b || c.seen.contains key then c
  else { c with seen := c.seen.insert key, adj := (c.adj.modify a (·.push b)).modify b (·.push a) }

private def without (m held : Nat) : Nat := m ^^^ (m &&& held)
private def argBits (n : Nat) : Nat := (argRegList.take n).foldl (fun m r => m ||| (1 <<< r.idx.toNat)) 0
private def allRegs : Nat := 0x3FE
private def savedRegs : Nat := 0x3C0

/-- Who is live with whom, as `Validate.checkAllocCert` sees it, with the registers and the costs of each value. -/
private def interference (f : Func) (blocks : Array Block) (blkMap : Std.HashMap BlockId Block)
    (weight : Std.HashMap BlockId Nat) (remat : Std.HashMap VReg UInt64) : Graph := Id.run do
  let (liveIn, liveOut) := blockLiveness f blocks
  let mut size := f.params.foldl max 0
  for blk in blocks do
    size := blk.params.foldl max size
    for s in blk.stmts do size := s.defRegs.foldl max size
  size := size + 1
  let isNode (v : VReg) : Bool := !remat.contains v
  let mut seen : Std.HashSet VReg := {}
  let mut nodes : Array VReg := #[]
  let mut clash : Clashes := { size, adj := Array.replicate size #[] }
  let mut mask : Array Nat := Array.replicate size allRegs
  let mut cost : Array Nat := Array.replicate size 0
  let mut aff : Array (Array (VReg × Nat)) := Array.replicate size #[]
  let mut pref : Array (Array (Nat × Nat)) := Array.replicate size #[]
  for v in f.params do
    if !seen.contains v then seen := seen.insert v; nodes := nodes.push v
  for blk in blocks do
    for v in blk.params do
      if !seen.contains v then seen := seen.insert v; nodes := nodes.push v
    for s in blk.stmts do
      for v in s.defRegs do
        if isNode v && !seen.contains v then seen := seen.insert v; nodes := nodes.push v
  -- function parameters
  for i in [0:f.params.size] do
    let a := f.params[i]!
    if i < 7 then pref := pref.modify a (·.push (argRegList.toArray[i]!.idx.toNat, 32))
    cost := cost.modify a (· + 32)
    for j in [i+1:f.params.size] do
      clash := clash.add a f.params[j]!
  for blk in blocks do
    let w := weight.getD blk.id 1
    -- block parameters
    for a in blk.params do
      for b in blk.params ++ (liveIn.getD blk.id {}).toArray do
        if isNode b then clash := clash.add a b
    -- edges
    for (t, args) in termEdges blk.term do
      if let some tb := blkMap.get? t then
        let we := min w (weight.getD t 1)
        for i in [0:min tb.params.size args.size] do
          let p := tb.params[i]!
          let a := args[i]!
          cost := cost.modify p (· + we)
          if isNode a && a != p then
            cost := cost.modify a (· + we)
            aff := (aff.modify a (·.push (p, we))).modify p (·.push (a, we))
    for v in termDirectUses blk.term do
      if isNode v then cost := cost.modify v (· + w)
    -- statements, backwards
    let mut live := liveOut.getD blk.id {}
    for v in termDirectUses blk.term do live := live.insert v
    for s in blk.stmts.reverse do
      let defs := s.defRegs
      for d in defs do
        if isNode d then
          cost := cost.modify d (· + w)
          for b in live.toArray ++ defs.toArray do
            if isNode b then clash := clash.add d b
      if s.isCallLike then
        let ok := without savedRegs (argBits s.callArgCount)
        for u in live.toArray do
          if !defs.contains u && isNode u then mask := mask.modify u (· &&& ok)
      let used := s.usedRegs
      if s.isCallLike then
        for i in [0:min used.size 7] do
          let a := used[i]!
          if isNode a then
            cost := cost.modify a (· + w / 2)
            pref := pref.modify a (·.push (argRegList.toArray[i]!.idx.toNat, w))
      else
        for u in used do
          if isNode u then cost := cost.modify u (· + w)
      if let .callTagWord _ w' _ _ := s then
        if isNode w' then pref := pref.modify w' (·.push (1, w))
      let link (aff : Array (Array (VReg × Nat))) (d l : VReg) :=
        if isNode d && isNode l && d != l then (aff.modify d (·.push (l, w))).modify l (·.push (d, w)) else aff
      match s with
      | .mov d l | .neg64 d l | .binImm _ d l _ => aff := link aff d l
      | .binOp op d l r =>
        aff := link aff d l
        if op.isCommutative then aff := link aff d r
      | _ => pure ()
      for d in defs do live := live.erase d
      for u in used do live := live.insert u
  return { size, nodes, adj := clash.adj, mask, cost, aff, pref }

/-- The register of each value; 0 stands for the stack. -/
private abbrev Colors := Array Nat

private def popCount (m : Nat) : Nat := (List.range 10).foldl (fun n r => if m.testBit r then n + 1 else n) 0

/-- What the copies of `v` save if it lies in register `c`. -/
private def gainOf (g : Graph) (col : Colors) (v c : Nat) : Nat :=
  (g.pref[v]!).foldl (init := (g.aff[v]!).foldl (init := 0) fun n (u, w) => if col[u]! == c then n + w else n)
    fun n (r, w) => if r == c then n + w else n

/-- What `v` saves in register `c`, against no register. -/
private def worth (g : Graph) (col : Colors) (v c : Nat) : Nat := if c == 0 then 0 else g.cost[v]! + gainOf g col v c

/-- Which registers the neighbours of `v` hold. -/
private def heldBits (g : Graph) (col : Colors) (v : VReg) : Nat :=
  (g.adj[v]!).foldl (init := 0) fun m u => m ||| (1 <<< col[u]!)

private def regOrder : List Nat := [1, 2, 3, 4, 5, 9, 8, 7, 6]

/-- The register of `m` that saves most. Between equals, one that a call would destroy. -/
private def bestOf (g : Graph) (col : Colors) (v m : Nat) : Nat × Nat := Id.run do
  let mut best := 0
  let mut score := 0
  for r in regOrder do
    if m.testBit r then
      let s := worth g col v r
      if s > score then best := r; score := s
  return (best, score)

/-- Copies whose two ends may be one: joined if the result is still easy to colour (Briggs). `rep` leads to the node
    that stands for `v`. -/
private def coalesce (g : Graph) : Graph × Array VReg := Id.run do
  let mut rep : Array VReg := (List.range g.size).toArray
  let mut sets : Array (Std.HashSet VReg) := Array.replicate g.size {}
  for v in g.nodes do sets := sets.set! v (Std.HashSet.ofArray g.adj[v]!)
  let mut mask := g.mask
  let mut cost := g.cost
  let mut moves : Array (VReg × VReg × Nat) := #[]
  for v in g.nodes do
    for (u, w) in g.aff[v]! do if v < u then moves := moves.push (v, u, w)
  moves := moves.qsort fun a b => a.2.2 > b.2.2 || (a.2.2 == b.2.2 && (a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)))
  for (v, u, _) in moves do
    let mut a := v
    while rep[a]! != a do a := rep[a]!
    let mut b := u
    while rep[b]! != b do b := rep[b]!
    if a != b && !sets[a]!.contains b then
      let m := mask[a]! &&& mask[b]!
      if m != 0 then
        let k := popCount m
        let mut hard := 0
        for n in sets[a]!.toArray do
          if mask[n]! &&& m != 0 && sets[n]!.size ≥ popCount mask[n]! then hard := hard + 1
        for n in sets[b]!.toArray do
          if !sets[a]!.contains n && mask[n]! &&& m != 0 && sets[n]!.size ≥ popCount mask[n]! then hard := hard + 1
        if hard < k then
          let nb := sets[b]!.toArray
          sets := sets.set! b {}
          for n in nb do
            sets := sets.modify n fun s => (s.erase b).insert a
          sets := sets.modify a fun s => nb.foldl (·.insert ·) s
          rep := rep.set! b a
          mask := mask.set! a m
          cost := cost.set! a (cost[a]! + cost[b]!)
  let mut root := rep
  let mut aff : Array (Array (VReg × Nat)) := Array.replicate g.size #[]
  let mut pref : Array (Array (Nat × Nat)) := Array.replicate g.size #[]
  for v in g.nodes do
    let mut a := v
    while rep[a]! != a do a := rep[a]!
    root := root.set! v a
  for v in g.nodes do
    let a := root[v]!
    pref := pref.modify a (· ++ g.pref[v]!)
    for (u, w) in g.aff[v]! do if root[u]! != a then aff := aff.modify a (·.push (root[u]!, w))
  let nodes := g.nodes.filter fun v => root[v]! == v
  return ({ g with nodes, adj := sets.map (·.toArray), mask, cost, aff, pref }, root)

/-- Take nodes off while they are easy to colour, else the one that costs least, then colour backwards. -/
private def paint (g : Graph) : Colors := Id.run do
  let mask := g.mask
  let mut deg : Array Nat := Array.replicate g.size 0
  let mut gone : Array Bool := Array.replicate g.size true
  for v in g.nodes do gone := gone.set! v false
  for v in g.nodes do
    deg := deg.set! v ((g.adj[v]!).foldl (fun n u => if mask[u]! &&& mask[v]! != 0 then n + 1 else n) 0)
  let mut order : Array VReg := #[]
  let mut easy : Array VReg := #[]
  for v in g.nodes do if deg[v]! < popCount mask[v]! then easy := easy.push v
  let mut left := g.nodes.size
  let mut rest := g.nodes
  while left > 0 do
    let mut v := 0
    let mut found := false
    while !easy.isEmpty && !found do
      let u := easy.back!
      easy := easy.pop
      if !gone[u]! then v := u; found := true
    if !found then
      rest := rest.filter (fun u => !gone[u]!)
      v := rest[0]!
      for u in rest do
        if g.cost[u]! * (deg[v]! + 1) * (deg[v]! + 1) < g.cost[v]! * (deg[u]! + 1) * (deg[u]! + 1) then v := u
    gone := gone.set! v true
    left := left - 1
    order := order.push v
    for u in g.adj[v]! do
      if !gone[u]! && mask[u]! &&& mask[v]! != 0 then
        let d := deg[u]! - 1
        deg := deg.set! u d
        if d < popCount mask[u]! then easy := easy.push u
  let mut col : Colors := Array.replicate g.size 0
  for v in order.reverse do
    col := col.set! v (bestOf g col v (without mask[v]! (heldBits g col v))).1
  return col

/-- Colours, and for each node and register how many neighbours hold it (`held[10 * v + c]`). -/
private structure Painted where
  col : Colors
  held : Array Nat

private def Painted.set (g : Graph) (p : Painted) (v c : Nat) : Painted := Id.run do
  let old := p.col[v]!
  if old == c then return p
  let mut held := p.held
  for u in g.adj[v]! do
    held := (held.modify (10 * u + old) (· - 1)).modify (10 * u + c) (· + 1)
  return { col := p.col.set! v c, held }

private def Painted.ofColors (g : Graph) (col : Colors) : Painted := Id.run do
  let mut held : Array Nat := Array.replicate (10 * g.size) 0
  for v in g.nodes do
    for u in g.adj[v]! do held := held.modify (10 * u + col[v]!) (· + 1)
  return { col, held }

/-- The registers `v` may take without a neighbour in the way. -/
private def Painted.free (g : Graph) (p : Painted) (v : VReg) : Nat := Id.run do
  let m := g.mask[v]!
  let mut out := 0
  for c in regOrder do
    if m.testBit c && p.held[10 * v + c]! == 0 then out := out ||| (1 <<< c)
  return out

/-- Give each node the register that saves most, where whoever holds it goes to his next best place. Every step saves
    something, so this ends. -/
private def improve (g : Graph) (start : Colors) (rounds : Nat) : Colors := Id.run do
  let mut p := Painted.ofColors g start
  let byCost := g.nodes.qsort fun a b => g.cost[a]! > g.cost[b]! || (g.cost[a]! == g.cost[b]! && a < b)
  let mut changed := true
  let mut round := 0
  while changed && round < rounds do
    changed := false
    round := round + 1
    for v in byCost do
      let here := p.col[v]!
      let now := worth g p.col v here
      -- what the holders of each register lose if they move on
      let mut mine : Array Nat := Array.replicate 10 0
      let mut better := false
      let mut busy := false
      for c in regOrder do
        if g.mask[v]!.testBit c && c != here then
          let m := worth g p.col v c
          if m > now then
            mine := mine.set! c m
            better := true
            if p.held[10 * v + c]! != 0 then busy := true
      if better then
        let mut loss : Array Nat := Array.replicate 10 0
        if busy then
          for u in g.adj[v]! do
            let c := p.col[u]!
            if c != 0 && mine[c]! > now + loss[c]! then
              let alt := (bestOf g p.col u (without (p.free g u) (1 <<< c))).2
              loss := loss.modify c (· + (worth g p.col u c - alt))
        let mut best := here
        let mut score := now
        for c in regOrder do
          if mine[c]! > score + loss[c]! then best := c; score := mine[c]! - loss[c]!
        if best != here then
          if p.held[10 * v + best]! == 0 then
            p := p.set g v best
            changed := true
          else
            let holders := ((g.adj[v]!).filter fun u => p.col[u]! == best).qsort (fun a b => g.cost[a]! > g.cost[b]!)
            let total (col : Colors) : Nat :=
              holders.foldl (fun n u => n + worth g col u col[u]!) (worth g col v col[v]!)
            let old := total p.col
            for u in holders do p := p.set g u 0
            p := p.set g v best
            for u in holders do
              p := p.set g u (bestOf g p.col u (p.free g u)).1
            if total p.col > old then changed := true
            else
              for u in holders do p := p.set g u 0
              p := p.set g v here
              for u in holders do p := p.set g u best
  return p.col

/-- Slots for what lies on the stack. Copies between two of the same slot cost nothing. -/
private def slots (g : Graph) (col : Colors) : Array Nat × Nat := Id.run do
  let spilled := (g.nodes.filter (fun v => col[v]! == 0)).qsort
    fun a b => g.cost[a]! > g.cost[b]! || (g.cost[a]! == g.cost[b]! && a < b)
  let mut slot : Array Nat := Array.replicate g.size 0
  let mut top := 0
  for _round in [0:3] do
    for v in spilled do
      let mut taken : Std.HashSet Nat := {}
      for u in g.adj[v]! do if slot[u]! != 0 then taken := taken.insert slot[u]!
      let mut best := 0
      let mut score := 0
      for (u, _) in g.aff[v]! do
        let s := slot[u]!
        if s != 0 && !taken.contains s then
          let n : Nat := (g.aff[v]!).foldl (fun (n : Nat) (u, w) => if slot[u]! == s then n + w else n) 0
          if n > score then best := s; score := n
      if best == 0 then
        best := 1
        while taken.contains best do best := best + 1
      slot := slot.set! v best
      top := max top best
  -- close gaps
  let mut used : Std.HashSet Nat := {}
  for v in spilled do used := used.insert slot[v]!
  let mut to : Array Nat := Array.replicate (top + 1) 0
  let mut n := 0
  for s in [1:top + 1] do
    if used.contains s then n := n + 1; to := to.set! s n
  return (slot.map (fun s => to.getD s 0), n)

/-! ### The order of the blocks -/

/-- How often each edge is taken: a branch stays in its loop 7 times out of 8, avoids errors, and is even otherwise. -/
private def edgeFreqs (blocks : Array Block) (pos : Std.HashMap BlockId Nat) (weight : Std.HashMap BlockId Nat) :
    Array (Array Nat) := Id.run do
  -- per block, its successors by position, with their shares of 1024
  let edges : Array (Array (Nat × Nat)) := blocks.map fun blk =>
    let ss := blk.term.succs
    let w := ss.map fun s => weight.getD s 1
    let share (i : Nat) : Nat :=
      if ss.size != 2 then 1024
      else
        let mine := w[i]!
        let other := w[1 - i]!
        if mine == other then 512
        else if mine > other then (if other == 1 then 1016 else 896)
        else if mine == 1 then 8 else 128
    (Array.range ss.size).map fun i => (pos.getD ss[i]! 0, share i)
  let mut freq : Array Nat := Array.replicate blocks.size 0
  for _pass in [0:24] do
    -- an edge back carries the last pass, an edge forward this one
    let mut into := (Array.replicate blocks.size 0).set! 0 (1 <<< 24)
    for i in [0:blocks.size] do
      for (j, s) in edges[i]! do
        if j ≤ i then into := into.modify j (· + freq[i]! * s / 1024)
    for i in [0:blocks.size] do
      freq := freq.set! i into[i]!
      for (j, s) in edges[i]! do
        if j > i then into := into.modify j (· + freq[i]! * s / 1024)
  return (Array.range blocks.size).map fun i => (edges[i]!).map fun (_, s) => freq[i]! * s / 1024 + 1

/-- Chain the blocks so that the jumps `CodeGen` can then leave out are the frequent ones. -/
private def layout (blocks : Array Block) (blkMap : Std.HashMap BlockId Block) (weight : Std.HashMap BlockId Nat)
    (locs : Std.HashMap VReg Loc) : Array Block := Id.run do
  let at_ (v : VReg) : Loc := locs.getD v (.reg SBPF.Reg.r0)
  let noop (t : BlockId) (args : Array VReg) : Bool := match blkMap.get? t with
    | some tb => (List.zip tb.params.toList args.toList).all fun (p, a) => at_ p == at_ a
    | none => true
  let mut pos : Std.HashMap BlockId Nat := {}
  for i in [0:blocks.size] do pos := pos.insert blocks[i]!.id i
  let freq := edgeFreqs blocks pos weight
  -- (saved, from, to), by position
  let mut links : Array (Nat × Nat × Nat) := #[]
  for i in [0:blocks.size] do
    let blk := blocks[i]!
    let w := freq[i]!
    let mut opts : Array (Nat × BlockId) := #[]
    match blk.term with
    | .jmp t _ => opts := #[(w[0]!, t)]
    | .br _ t ta e ea =>
      if noop t ta && noop e ea then opts := #[(w[1]!, t), (w[1]!, e)] else opts := #[(w[1]!, e)]
    | .brCmp _ _ _ t ta e ea | .brCmpImm _ _ _ t ta e ea =>
      if noop t ta && noop e ea then opts := #[(w[1]!, t), (w[1]!, e)]
      else if noop t ta then opts := #[(w[1]!, e)]
      else if noop e ea then opts := #[(w[0]!, t)]
      else opts := #[(w[1]!, e)]
    | _ => pure ()
    for (s, t) in opts do
      let j := pos.getD t 0
      if j != 0 && j != i then links := links.push (s, i, j)
  -- the most frequent first; between equals, those that already follow each other
  let far (i j : Nat) : Nat := if j == i + 1 then 0 else 1
  links := links.qsort fun (s, i, j) (s', i', j') =>
    s > s' || (s == s' && (far i j < far i' j' || (far i j == far i' j' && (i < i' || (i == i' && j < j')))))
  let mut next : Array (Option Nat) := Array.replicate blocks.size none
  let mut hasPrev : Array Bool := Array.replicate blocks.size false
  let mut last : Array Nat := (List.range blocks.size).toArray -- of a chain's first block: its last one
  let mut first : Array Nat := last -- and the other way round
  for (_, i, j) in links do
    if (next[i]!).isNone && !hasPrev[j]! && first[i]! != j then
      next := next.set! i (some j)
      hasPrev := hasPrev.set! j true
      let a := first[i]!
      let z := last[j]!
      last := last.set! a z
      first := first.set! z a
  let mut out : Array Block := #[]
  for i in [0:blocks.size] do
    if !hasPrev[i]! then
      let mut at' := some i
      while at'.isSome do
        out := out.push blocks[at'.get!]!
        at' := next[at'.get!]!
  return out

/-- Allocate registers, and stack slots for what does not fit, for `f`. `r5` is `CodeGen`'s second scratch register:
    if the first result makes `CodeGen` use it, no value goes there. -/
def allocateRegisters (f : Func) : AllocResult := Id.run do
  let blocks := orderBlocksRPO f
  let mut blkMap : Std.HashMap BlockId Block := {}
  for b in blocks do blkMap := blkMap.insert b.id b
  let remat := collectRematConsts f
  let weight := blockWeights blocks blkMap remat
  let g := interference f blocks blkMap weight remat
  let base := ((f.stackAllocBytes + 7) / 8) * 8
  let place (g : Graph) : Std.HashMap VReg Loc × Nat × Nat := Id.run do
    let (h, root) := coalesce g
    let small := improve h (paint h) 6
    let mut start : Colors := Array.replicate g.size 0
    for v in g.nodes do start := start.set! v small[root[v]!]!
    let col := improve g start 12
    let (slot, n) := slots g col
    let mut locs : Std.HashMap VReg Loc := {}
    let mut spills := 0
    for v in g.nodes do
      if col[v]! != 0 then locs := locs.insert v (.reg ⟨col[v]!.toUInt8⟩)
      else
        locs := locs.insert v (.stack (Int16.ofInt (-(base + 8 * slot[v]! : Nat))))
        spills := spills + 1
    return (remat.fold (fun m v c => m.insert v (.imm c)) locs, base + 8 * n, spills)
  let mut (locs, totalStackBytes, spillCount) := place g
  let usesScratch := funcUsesScratchR5 f locs
  if usesScratch then
    (locs, totalStackBytes, spillCount) := place { g with mask := g.mask.map (· &&& 0x3DE) }
  return { locs, orderedBlocks := layout blocks blkMap weight locs, totalStackBytes, spillCount, usesScratch }

end LeanSVM.Compiler

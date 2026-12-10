/-
  LeanSVM.Compiler.RegAlloc
  Exact iterative CFG liveness analysis + loop-aware block layout + coalescing linear-scan
  register allocator targeting Solana sBPF (`r0..r9`, `r10`).
  - Places loop bodies immediately adjacent to loop headers.
  - Computes exact per-block `liveIn` / `liveOut` fixed-point dataflow sets.
  - Coalesces 2-address ALU dst with dying lhs and block params with incoming edge args!
  - Prioritizes callee-saved `r6..r9` for call/syscall-crossing live ranges.
  - Supports multi-parameter functions (`params[0..4]` prefer `r1..r5`).
  - Guarantees **0 spill bytes** whenever live values fit in registers.
-/
import LeanSVM.Compiler.IR
import LeanSVM.SBPF.ISA
import Std.Data.HashMap
import Std.Data.HashSet

namespace LeanSVM.Compiler

/-- Physical allocation location for a virtual register `VReg`. -/
inductive Loc where
  | reg (r : SBPF.Reg)
  | stack (off : Int16) -- negative offset from `r10`, e.g. `-8`, `-16`, ...
  | imm (val : UInt64)  -- rematerialized SSA constant (0 registers, 0 spills!)
  deriving Repr, BEq, Inhabited

/-- Result of register allocation for a function. -/
structure AllocResult where
  locs            : Std.HashMap VReg Loc
  orderedBlocks   : Array Block
  totalStackBytes : Nat -- aligned to 8 bytes (`stackAllocBytes + spillBytes`)
  spillCount      : Nat
  usesScratch     : Bool -- informational only (not read by CodeGen or the validator)

/-- Order blocks in loop-friendly RPO so loop bodies stay next to their headers
    and cold error-exit blocks sink to the tail. -/
def orderBlocksRPO (f : Func) : Array Block := Id.run do
  let mut blkMap : Std.HashMap BlockId Block := {}
  for b in f.blocks do blkMap := blkMap.insert b.id b

  let isShortExit (bid : BlockId) : Bool :=
    match blkMap.get? bid with
    | some blk => blk.term.succs.isEmpty
    | none => false

  let reaches (start target : BlockId) : Bool := Id.run do
    let mut vis : Std.HashSet BlockId := {}
    let mut q : Array BlockId := #[start]
    vis := vis.insert start
    let mut qi := 0
    while qi < q.size do
      let cur := q[qi]!
      qi := qi + 1
      if let some blk := blkMap.get? cur then
        for s in blk.term.succs do
          if s == target then return true
          if !vis.contains s then
            vis := vis.insert s
            q := q.push s
    return false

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
            let s0Loops := reaches s0 bid
            let s1Loops := reaches s1 bid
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

private structure LiveInterval where
  vreg         : VReg
  startPos     : Nat
  endPos       : Nat
  useCount     : Nat
  crossesCall  : Bool
  preferReg?   : Option SBPF.Reg := none
  coalesceSrc? : Option VReg := none
  /-- Exact live ranges `[start, end)` (sorted, disjoint, one per block where the value is live),
      so values may share a register inside each other's lifetime holes. -/
  ranges       : Array (Nat × Nat) := #[]
  deriving Repr, Inhabited

/-- Two sorted range lists overlap (`[s1, e1)` and `[s2, e2)` intersect when `s1 < e2 ∧ s2 < e1`). -/
private def rangesIntersect (a b : Array (Nat × Nat)) : Bool := Id.run do
  let mut i := 0
  let mut j := 0
  while i < a.size && j < b.size do
    let (s1, e1) := a[i]!
    let (s2, e2) := b[j]!
    if s1 < e2 && s2 < e1 then return true
    if e1 <= e2 then i := i + 1 else j := j + 1
  return false

/-- Compute exact per-block `liveIn` / `liveOut` dataflow sets + register coalescing hints. -/
private def computeIntervals (f : Func) (blocks : Array Block) :
    Array LiveInterval × Array LiveInterval := Id.run do
  let mut blkUse : Std.HashMap BlockId (Std.HashSet VReg) := {}
  let mut blkDef : Std.HashMap BlockId (Std.HashSet VReg) := {}
  let mut useCounts : Std.HashMap VReg Nat := {}
  let mut coalesceHints : Std.HashMap VReg VReg := {}

  let bumpUse (m : Std.HashMap VReg Nat) (v : VReg) (w : Nat) : Std.HashMap VReg Nat :=
    m.insert v (m.getD v 0 + w)

  let mut blkMap : Std.HashMap BlockId Block := {}
  let mut blkIdx : Std.HashMap BlockId Nat := {}
  for idx in [0:blocks.size] do
    let blk := blocks[idx]!
    blkMap := blkMap.insert blk.id blk
    blkIdx := blkIdx.insert blk.id idx

  -- Detect natural loop blocks (any block between a back-edge target and its source in RPO)
  -- and weight their uses 10x so loop-carried variables always win physical registers!
  let mut inLoop : Std.HashSet BlockId := {}
  for idx in [0:blocks.size] do
    let blk := blocks[idx]!
    for s in blk.term.succs do
      if let some sIdx := blkIdx.get? s then
        if sIdx <= idx then
          for li in [sIdx : idx + 1] do
            inLoop := inLoop.insert blocks[li]!.id

  for blk in blocks do
    let w : Nat := if inLoop.contains blk.id then 10 else 1
    let mut uses : Std.HashSet VReg := {}
    let mut defs : Std.HashSet VReg := {}
    for bp in blk.params do defs := defs.insert bp
    if blk.id == 0 then
      for fp in f.params do defs := defs.insert fp
    for s in blk.stmts do
      for u in s.usedRegs do
        useCounts := bumpUse useCounts u w
        if !defs.contains u then uses := uses.insert u
      if let some d := s.defReg? then
        defs := defs.insert d
        -- Coalescing hint: 2-address ALU `dst = op lhs, ...` prefers `lhs`'s register!
        match s with
        | .binOp _ d l _ | .binImm _ d l _ | .mov d l | .neg64 d l =>
          coalesceHints := coalesceHints.insert d l
        | _ => pure ()
    for u in blk.term.usedRegs do
      useCounts := bumpUse useCounts u w
      if !defs.contains u then uses := uses.insert u
    -- Coalescing hint: block parameters prefer their incoming edge arguments!
    let recordEdgeHints (m : Std.HashMap VReg VReg) (tgt : BlockId) (args : Array VReg) :=
      match blkMap.get? tgt with
      | none => m
      | some tb => Id.run do
        let mut h := m
        for i in [0:min tb.params.size args.size] do
          let p := tb.params[i]!
          if !h.contains p then h := h.insert p args[i]!
        return h
    match blk.term with
    | .jmp t a => coalesceHints := recordEdgeHints coalesceHints t a
    | .br _ t ta e ea | .brCmp _ _ _ t ta e ea | .brCmpImm _ _ _ t ta e ea =>
      coalesceHints := recordEdgeHints (recordEdgeHints coalesceHints t ta) e ea
    | _ => pure ()
    blkUse := blkUse.insert blk.id uses
    blkDef := blkDef.insert blk.id defs

  let mut blkParams : Std.HashMap BlockId (Std.HashSet VReg) := {}
  for blk in blocks do
    let mut ps : Std.HashSet VReg := {}
    for p in blk.params do ps := ps.insert p
    blkParams := blkParams.insert blk.id ps

  let mut liveIn  : Std.HashMap BlockId (Std.HashSet VReg) := {}
  let mut liveOut : Std.HashMap BlockId (Std.HashSet VReg) := {}
  for blk in blocks do
    liveIn  := liveIn.insert blk.id (blkUse.getD blk.id {})
    liveOut := liveOut.insert blk.id {}

  let mut changed := true
  while changed do
    changed := false
    let mut bi := blocks.size
    while bi > 0 do
      bi := bi - 1
      let blk := blocks[bi]!
      let mut outSet := liveOut.getD blk.id {}
      for s in blk.term.succs do
        let sIn := liveIn.getD s {}
        let sPs := blkParams.getD s {}
        for v in sIn.toList do
          if !sPs.contains v && !outSet.contains v then
            outSet := outSet.insert v
            changed := true
      liveOut := liveOut.insert blk.id outSet

      let mut inSet := liveIn.getD blk.id {}
      let bDef := blkDef.getD blk.id {}
      for v in outSet.toList do
        if !bDef.contains v && !inSet.contains v then
          inSet := inSet.insert v
          changed := true
      liveIn := liveIn.insert blk.id inSet

  let mut firstDef : Std.HashMap VReg Nat := {}
  let mut lastUse  : Std.HashMap VReg Nat := {}
  let mut callPositions : Array Nat := #[]
  let mut pos : Nat := 1

  let recStart (m : Std.HashMap VReg Nat) (v : VReg) (p : Nat) : Std.HashMap VReg Nat :=
    match m.get? v with
    | some old => m.insert v (min old p)
    | none => m.insert v p

  let recEnd (m : Std.HashMap VReg Nat) (v : VReg) (p : Nat) : Std.HashMap VReg Nat :=
    match m.get? v with
    | some old => m.insert v (max old p)
    | none => m.insert v p

  for p in f.params do
    firstDef := recStart firstDef p 0
    lastUse  := recEnd lastUse p 0

  for blk in blocks do
    let bStart := pos
    for bp in blk.params do
      firstDef := recStart firstDef bp bStart
      lastUse  := recEnd lastUse bp bStart
    for v in (liveIn.getD blk.id {}).toList do
      firstDef := recStart firstDef v bStart
      lastUse  := recEnd lastUse v bStart
    pos := pos + 1
    for s in blk.stmts do
      for u in s.usedRegs do
        lastUse := recEnd lastUse u pos
      if s.isCallLike then
        callPositions := callPositions.push pos
      if let some d := s.defReg? then
        firstDef := recStart firstDef d pos
        lastUse  := recEnd lastUse d pos
      pos := pos + 1
    let bEnd := pos
    for u in blk.term.usedRegs do
      lastUse := recEnd lastUse u bEnd
    for v in (liveOut.getD blk.id {}).toList do
      lastUse := recEnd lastUse v bEnd
    pos := pos + 1

  let argRegs := #[SBPF.Reg.r1, SBPF.Reg.r2, SBPF.Reg.r3, SBPF.Reg.r4, SBPF.Reg.r5]
  let mut paramPref : Std.HashMap VReg SBPF.Reg := {}
  for idx in [0:min f.params.size 5] do
    paramPref := paramPref.insert f.params[idx]! argRegs[idx]!
  -- Caller-side call/syscall argument register preferences (`args[i] → argRegs[i]`):
  -- eliminates argument-shuffling `mov` chains before local calls and syscalls!
  for blk in blocks do
    for s in blk.stmts do
      match s with
      | .call _ _ args | .syscall _ _ args =>
        for idx in [0:min args.size 5] do
          let av := args[idx]!
          if !paramPref.contains av then
            paramPref := paramPref.insert av argRegs[idx]!
      | _ => pure ()
  -- Hint shared `ret(p)` tail blocks and their incoming edge args to `r1` so error-return edges are 0-insn no-ops!
  let mut sharedRetBlks : Std.HashSet BlockId := {}
  for blk in blocks do
    if blk.id != 0 && blk.params.size == 1 && blk.stmts.isEmpty then
      match blk.term with
      | .ret rv =>
        if rv == blk.params[0]! then
          sharedRetBlks := sharedRetBlks.insert blk.id
          if !paramPref.contains rv then paramPref := paramPref.insert rv SBPF.Reg.r1
      | _ => pure ()
  if !sharedRetBlks.isEmpty then
    let hintRetEdge (m : Std.HashMap VReg SBPF.Reg) (tgt : BlockId) (args : Array VReg) :=
      if sharedRetBlks.contains tgt && args.size == 1 && !m.contains args[0]! then
        m.insert args[0]! SBPF.Reg.r1
      else m
    for blk in blocks do
      match blk.term with
      | .jmp t a => paramPref := hintRetEdge paramPref t a
      | .br _ t ta e ea | .brCmp _ _ _ t ta e ea | .brCmpImm _ _ _ t ta e ea =>
        paramPref := hintRetEdge (hintRetEdge paramPref t ta) e ea
      | _ => pure ()

  -- Exact per-block live ranges (lifetime holes): a value occupies its location only in the
  -- blocks where it is live, from block entry (or its definition) to its last use in the block
  -- (or the block's terminator if it is live-out). Same position numbering as above.
  let mut ranges : Std.HashMap VReg (Array (Nat × Nat)) := {}
  let mut rpos : Nat := 1
  for blk in blocks do
    let bStart := rpos
    let mut lStart : Std.HashMap VReg Nat := {}
    let mut lEnd : Std.HashMap VReg Nat := {}
    if blk.id == 0 then
      for p in f.params do
        lStart := lStart.insert p 0
        lEnd := lEnd.insert p 0
    for bp in blk.params do
      if !lStart.contains bp then
        lStart := lStart.insert bp bStart
        lEnd := lEnd.insert bp bStart
    for v in (liveIn.getD blk.id {}).toList do
      if !lStart.contains v then
        lStart := lStart.insert v bStart
        lEnd := lEnd.insert v bStart
    rpos := rpos + 1
    for s in blk.stmts do
      for u in s.usedRegs do
        if !lStart.contains u then lStart := lStart.insert u bStart
        lEnd := lEnd.insert u (max (lEnd.getD u rpos) rpos)
      if let some d := s.defReg? then
        if !lStart.contains d then lStart := lStart.insert d rpos
        lEnd := lEnd.insert d (max (lEnd.getD d rpos) rpos)
      rpos := rpos + 1
    let bEnd := rpos
    for u in blk.term.usedRegs do
      if !lStart.contains u then lStart := lStart.insert u bStart
      lEnd := lEnd.insert u bEnd
    for v in (liveOut.getD blk.id {}).toList do
      if !lStart.contains v then lStart := lStart.insert v bStart
      lEnd := lEnd.insert v bEnd
    rpos := rpos + 1
    for (v, st) in lStart.toList do
      let en := max (lEnd.getD v st) (st + 1)
      ranges := ranges.insert v ((ranges.getD v #[]).push (st, en))

  -- Two interval sets: `exact` (lifetime holes, exact call crossing) and `legacy` (one
  -- `[firstDef, lastUse]` span per value, as before), so the old allocation can be kept verbatim
  -- for functions it already handles without spills or `r5` scratch.
  let mut intervals : Array LiveInterval := #[]
  let mut legacy : Array LiveInterval := #[]
  for (v, dPos) in firstDef.toList do
    let uPos := max (lastUse.getD v dPos) (dPos + 1)
    let rs := (ranges.getD v #[(dPos, uPos)]).qsort (fun a b => a.1 < b.1)
    -- A value crosses a call only if it is live strictly across the call position.
    let mut crosses := false
    let mut spanCrosses := false
    for cp in callPositions do
      if dPos < cp && cp < uPos then spanCrosses := true
      if rs.any (fun r => r.1 < cp && cp < r.2) then crosses := true
    let base : LiveInterval := {
      vreg := v
      startPos := dPos
      endPos := uPos
      useCount := useCounts.getD v 1
      crossesCall := crosses
      preferReg? := if crosses then none else paramPref.get? v
      coalesceSrc? := coalesceHints.get? v
      ranges := rs
    }
    intervals := intervals.push base
    legacy := legacy.push { base with
      crossesCall := spanCrosses
      preferReg? := if spanCrosses then none else paramPref.get? v
      ranges := #[(dPos, uPos)] }
  let byStart (a b : LiveInterval) : Bool :=
    if a.startPos != b.startPos then a.startPos < b.startPos else a.vreg < b.vreg
  return (intervals.qsort byStart, legacy.qsort byStart)

/-- Run coalescing linear-scan allocation with caller-saved and callee-saved register pools. -/
private def runLinearScan (intervals : Array LiveInterval)
    (callerRegs calleeRegs : Array SBPF.Reg) (baseStackBytes : Nat) :
    Std.HashMap VReg Loc × Nat × Nat := Id.run do
  let mut locs : Std.HashMap VReg Loc := {}
  let mut active : Array (LiveInterval × SBPF.Reg) := #[]
  let mut activeSpills : Array (LiveInterval × Int16) := #[]
  -- Track `(slotOff, freedAtPos)` so a recycled slot is ONLY given to an interval with `startPos >= freedAtPos`!
  let mut freeSpillSlots : Array (Int16 × Nat) := #[]
  let mut nextSpillOff : Nat := ((baseStackBytes + 7) / 8) * 8
  let mut spillCount : Nat := 0

  let isRegFree (act : Array (LiveInterval × SBPF.Reg)) (r : SBPF.Reg) : Bool :=
    act.all (fun p => p.2 != r)

  for iv in intervals do
    -- Expire active register intervals
    active := active.filter (fun p => p.1.endPos > iv.startPos)
    -- Expire active spill intervals & record the exact position they became free
    let mut stillSpilled : Array (LiveInterval × Int16) := #[]
    for sp in activeSpills do
      if sp.1.endPos <= iv.startPos then
        freeSpillSlots := freeSpillSlots.push (sp.2, sp.1.endPos)
      else
        stillSpilled := stillSpilled.push sp
    activeSpills := stillSpilled

    let basePool : Array SBPF.Reg :=
      if iv.crossesCall then calleeRegs else callerRegs ++ calleeRegs

    let hintReg? : Option SBPF.Reg :=
      match iv.preferReg? with
      | some pr => some pr
      | none =>
        match iv.coalesceSrc? with
        | some srcV =>
          match locs.get? srcV with
          | some (.reg sr) => if basePool.contains sr then some sr else none
          | _ => none
        | none => none

    let candidates : Array SBPF.Reg :=
      match hintReg? with
      | some hr =>
        if basePool.contains hr then #[hr] ++ basePool.filter (· != hr) else basePool
      | none => basePool

    let mut chosen? : Option SBPF.Reg := none
    for r in candidates do
      if isRegFree active r then
        chosen? := some r
        break

    match chosen? with
    | some r =>
      locs := locs.insert iv.vreg (.reg r)
      active := active.push (iv, r)
    | none =>
      let mut bestIdx? : Option Nat := none
      let mut bestScore : Nat := iv.useCount
      let mut bestEnd : Nat := iv.endPos
      for idx in [0:active.size] do
        let (aiv, ar) := active[idx]!
        if !iv.crossesCall || calleeRegs.contains ar then
          if aiv.useCount < bestScore || (aiv.useCount == bestScore && aiv.endPos > bestEnd) then
            bestScore := aiv.useCount
            bestEnd := aiv.endPos
            bestIdx? := some idx

      -- Determine which interval is actually being spilled so we check its `startPos`!
      let targetStart : Nat :=
        match bestIdx? with
        | some bIdx => active[bIdx]!.1.startPos
        | none => iv.startPos

      -- Reuse a freed spill slot ONLY if it was freed at or before `targetStart`!
      let mut recycleIdx? : Option Nat := none
      for si in [0:freeSpillSlots.size] do
        if freeSpillSlots[si]!.2 <= targetStart then
          recycleIdx? := some si
          break

      let spillOff : Int16 ←
        match recycleIdx? with
        | some si =>
          let s := freeSpillSlots[si]!.1
          freeSpillSlots := freeSpillSlots.eraseIdx! si
          pure s
        | none =>
          nextSpillOff := nextSpillOff + 8
          pure (Int16.ofInt (-(nextSpillOff : Int)))

      spillCount := spillCount + 1
      let spillLoc := Loc.stack spillOff
      match bestIdx? with
      | some bIdx =>
        let (evicted, reg) := active[bIdx]!
        locs := locs.insert evicted.vreg spillLoc
        activeSpills := activeSpills.push (evicted, spillOff)
        locs := locs.insert iv.vreg (.reg reg)
        active := active.set! bIdx (iv, reg)
      | none =>
        locs := locs.insert iv.vreg spillLoc
        activeSpills := activeSpills.push (iv, spillOff)

  return (locs, nextSpillOff, spillCount)

/-- Sort and merge ranges into the disjoint sorted form `rangesIntersect` expects. -/
private def normalizeRanges (rs : Array (Nat × Nat)) : Array (Nat × Nat) := Id.run do
  let sorted := rs.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))
  let mut out : Array (Nat × Nat) := #[]
  for r in sorted do
    match out.back? with
    | some (s, e) =>
      if r.1 <= e then out := out.pop.push (s, max e r.2) else out := out.push r
    | none => out := out.push r
  return out

/-- Priority allocation over exact live ranges: intervals are colored heaviest-first (loop-weighted
    use count), each taking its hinted register or the first register / spill slot whose occupants'
    live ranges do not intersect its own. Same location model as `runLinearScan`. -/
private def runPriority (intervals : Array LiveInterval)
    (callerRegs calleeRegs : Array SBPF.Reg) (baseStackBytes : Nat)
    (r5Blocked : Array (Nat × Nat) := #[]) :
    Std.HashMap VReg Loc × Nat × Nat := Id.run do
  let order := intervals.qsort (fun a b =>
    a.useCount > b.useCount || (a.useCount == b.useCount && a.startPos < b.startPos))
  let mut locs : Std.HashMap VReg Loc := {}
  -- Per physical register (by index), the union of its occupants' live ranges.
  let mut regOcc : Array (Array (Nat × Nat)) := Array.replicate 11 #[]
  regOcc := regOcc.set! 5 r5Blocked
  let mut slots : Array (Int16 × Array (Nat × Nat)) := #[]
  let mut nextSpillOff : Nat := ((baseStackBytes + 7) / 8) * 8
  let mut spillCount : Nat := 0
  for iv in order do
    let basePool : Array SBPF.Reg :=
      if iv.crossesCall then calleeRegs else callerRegs ++ calleeRegs
    let hintReg? : Option SBPF.Reg :=
      match iv.preferReg? with
      | some pr => some pr
      | none =>
        match iv.coalesceSrc? with
        | some srcV =>
          match locs.get? srcV with
          | some (.reg sr) => some sr
          | _ => none
        | none => none
    let candidates : Array SBPF.Reg :=
      match hintReg? with
      | some hr => if basePool.contains hr then #[hr] ++ basePool.filter (· != hr) else basePool
      | none => basePool
    let mut chosen? : Option SBPF.Reg := none
    for r in candidates do
      if !rangesIntersect regOcc[r.idx.toNat]! iv.ranges then
        chosen? := some r
        break
    match chosen? with
    | some r =>
      locs := locs.insert iv.vreg (.reg r)
      regOcc := regOcc.set! r.idx.toNat (normalizeRanges (regOcc[r.idx.toNat]! ++ iv.ranges))
    | none =>
      spillCount := spillCount + 1
      let mut slot? : Option Nat := none
      for si in [0:slots.size] do
        if !rangesIntersect slots[si]!.2 iv.ranges then
          slot? := some si
          break
      match slot? with
      | some si =>
        let (off, occ) := slots[si]!
        locs := locs.insert iv.vreg (.stack off)
        slots := slots.set! si (off, normalizeRanges (occ ++ iv.ranges))
      | none =>
        nextSpillOff := nextSpillOff + 8
        let off := Int16.ofInt (-(nextSpillOff : Int))
        locs := locs.insert iv.vreg (.stack off)
        slots := slots.push (off, iv.ranges)
  return (locs, nextSpillOff, spillCount)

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
      if let some d := s.defReg? then
        defCount := defCount.insert d (defCount.getD d 0 + 1)
      match s with
      | .constImm d v => constVals := constVals.insert d v
      | _ => pure ()
  let mut remat : Std.HashMap VReg UInt64 := {}
  for (v, val) in constVals.toList do
    if defCount.getD v 0 == 1 then
      remat := remat.insert v val
  return remat

/-- Check whether `CodeGen` will ever use `Reg.r5` as a scratch register for `f` under `locs`
    (any non-register operand in a second-operand `loadVReg _ _ r5` position). -/
def funcUsesScratchR5 (f : Func) (locs : Std.HashMap VReg Loc) : Bool :=
  let isNonReg (v : VReg) : Bool :=
    match locs.get? v with
    | some (.reg _) => false
    | some (.stack _) | some (.imm _) => true
    | none => false
  f.blocks.any fun blk =>
    (blk.stmts.any fun s =>
      match s with
      | .binOp _ _ _ r => isNonReg r
      | .cmp _ _ _ r => isNonReg r
      | .store _ _ _ v => isNonReg v
      | _ => false) ||
    match blk.term with
    | .brCmp _ _ r _ _ _ _ => isNonReg r
    | _ => false

/-- Exact `r5` scratch positions of `CodeGen` under `locs`, as blocker ranges in the
    `computeIntervals` position numbering. `[p - 1, p + 1)` overlaps exactly the values that are
    used, defined, or live across position `p` (the set `stmtRegSafety` / `checkAllocCert` require
    to stay out of `r5`). Conservative: any stack/imm-to-stack edge move counts as using `r5`. -/
private def r5ScratchRanges (blocks : Array Block) (locs : Std.HashMap VReg Loc) :
    Array (Nat × Nat) := Id.run do
  let nonReg (v : VReg) : Bool :=
    match locs.get? v with
    | some (.reg _) => false
    | some _ => true
    | none => false
  let isStack (v : VReg) : Bool :=
    match locs.get? v with
    | some (.stack _) => true
    | _ => false
  let mut starts : Std.HashMap BlockId Nat := {}
  let mut blkMap : Std.HashMap BlockId Block := {}
  let mut pos : Nat := 1
  for blk in blocks do
    starts := starts.insert blk.id pos
    blkMap := blkMap.insert blk.id blk
    pos := pos + blk.stmts.size + 2
  let mut out : Array (Nat × Nat) := #[]
  pos := 1
  for blk in blocks do
    pos := pos + 1
    for s in blk.stmts do
      let scratch :=
        match s with
        | .binOp _ _ _ r => nonReg r
        | .cmp _ _ _ r => nonReg r
        | .store _ _ _ v => nonReg v
        | _ => false
      if scratch then out := out.push (pos - 1, pos + 1)
      pos := pos + 1
    let bEnd := pos
    match blk.term with
    | .brCmp _ _ r _ _ _ _ => if nonReg r then out := out.push (bEnd - 1, bEnd + 1)
    | _ => pure ()
    let edges : Array (BlockId × Array VReg) :=
      match blk.term with
      | .jmp t a => #[(t, a)]
      | .br _ t ta e ea | .brCmp _ _ _ t ta e ea | .brCmpImm _ _ _ t ta e ea => #[(t, ta), (e, ea)]
      | _ => #[]
    for (t, args) in edges do
      if let some tb := blkMap.get? t then
        let n := min tb.params.size args.size
        if (List.range n).any (fun i => isStack tb.params[i]! && nonReg args[i]!) then
          let ts := starts.getD t 0
          out := out.push (bEnd - 1, bEnd + 1) |>.push (ts, ts + 1)
    pos := pos + 1
  return out

/-- Candidate allocations for `f`, most preferred first. The last one is always the allocation the
    previous allocator produced; `pickAlloc` (ProgramRefinement) takes the first candidate that passes
    the allocation-dependent validator checks, falling back to that last one.
    1. Unchanged fast path: the span-based linear scan, kept verbatim when it needs no spill and no
       `r5` scratch (bit-identical code for every such function).
    2. Otherwise: a priority allocation over exact live ranges (lifetime holes, exact call crossing,
       `r5` blocked only at its exact scratch positions), unless the old `r1..r4` linear scan
       spills strictly less (loop-weighted), then that old scan. -/
def allocateRegistersCandidates (f : Func) : List AllocResult :=
  let ordered := orderBlocksRPO f
  let rematConsts := collectRematConsts f
  let (allIntervals, allLegacy) := computeIntervals f ordered
  -- Exclude rematerialized constants from register/spill allocation!
  let intervals := allIntervals.filter (fun iv => !rematConsts.contains iv.vreg)
  let legacyIvs := allLegacy.filter (fun iv => !rematConsts.contains iv.vreg)
  let addImmLocs (m : Std.HashMap VReg Loc) : Std.HashMap VReg Loc :=
    rematConsts.fold (init := m) fun acc v val => acc.insert v (.imm val)
  let callee := #[SBPF.Reg.r6, SBPF.Reg.r7, SBPF.Reg.r8, SBPF.Reg.r9]
  let callerFull := #[SBPF.Reg.r1, SBPF.Reg.r2, SBPF.Reg.r3, SBPF.Reg.r4, SBPF.Reg.r5]
  let (locs1, stack1, spills1) := runLinearScan legacyIvs callerFull callee f.stackAllocBytes
  let locs1Full := addImmLocs locs1
  if spills1 == 0 && !funcUsesScratchR5 f locs1Full then
    [{ locs := locs1Full, orderedBlocks := ordered, totalStackBytes := stack1, spillCount := 0, usesScratch := false }]
  else
    let callerSpill := #[SBPF.Reg.r1, SBPF.Reg.r2, SBPF.Reg.r3, SBPF.Reg.r4]
    let (locs2, stack2, spills2) := runLinearScan legacyIvs callerSpill callee f.stackAllocBytes
    let legacy : AllocResult :=
      { locs := addImmLocs locs2, orderedBlocks := ordered, totalStackBytes := stack2, spillCount := spills2, usesScratch := true }
    -- Re-run with the previous allocation's `r5` scratch positions blocked until they stop growing.
    let exact? : Option AllocResult := Id.run do
      let mut blocked : Array (Nat × Nat) := normalizeRanges (r5ScratchRanges ordered locs1Full)
      for _ in [0:4] do
        let (locs3, stack3, spills3) :=
          runPriority intervals callerFull callee f.stackAllocBytes blocked
        let locs3Full := addImmLocs locs3
        let grown := normalizeRanges (blocked ++ r5ScratchRanges ordered locs3Full)
        if grown == blocked then
          return some { locs := locs3Full, orderedBlocks := ordered, totalStackBytes := stack3,
                        spillCount := spills3, usesScratch := true }
        blocked := grown
      return none
    -- Prefer the exact allocation unless it spills strictly more (loop-weighted uses of spilled values).
    let spillCost (a : AllocResult) : Nat :=
      intervals.foldl (fun acc iv =>
        match a.locs.get? iv.vreg with
        | some (.stack _) => acc + iv.useCount + 1
        | _ => acc) 0
    match exact? with
    | some e => if spillCost legacy < spillCost e then [legacy] else [e, legacy]
    | none => [legacy]

/-- Allocate physical sBPF registers (and minimal stack spill slots only if required) for `f`.
    Unvalidated head candidate; the compiler uses `pickAlloc` (ProgramRefinement), which validates. -/
def allocateRegisters (f : Func) : AllocResult :=
  match allocateRegistersCandidates f with
  | a :: _ => a
  | [] => { locs := {}, orderedBlocks := orderBlocksRPO f, totalStackBytes := 0, spillCount := 0, usesScratch := false }

end LeanSVM.Compiler

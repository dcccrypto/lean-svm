/-
  LeanSVM.Compiler.MachineReplayWalk (`lean-svm#173`): the machine replay check in one pass.

  `checkFunctionReplayFast` finds each block's terminator by generating the whole function once
  per block. Here the blocks are walked in order, each emitted once, and the terminator position
  is where the walk stands. `checkFunctionReplayFast_of_walk` shows that this is enough.
-/
import LeanSVM.Compiler.CodeTree
import LeanSVM.Compiler.MachineReplayFast
import LeanSVM.Compiler.MachineReplayCalls
import LeanSVM.Compiler.EmitAppend
import LeanSVM.Compiler.LabelTree

set_option autoImplicit false

deriving instance DecidableEq for LeanSVM.Compiler.Func

namespace LeanSVM.Compiler.MachineReplayWalk

open LeanSVM.SBPF LeanSVM.Compiler LeanSVM.Compiler.Proofs LeanSVM.Compiler.MachineReplayFast
open LeanSVM.Compiler.ProgramRefinement LeanSVM.Compiler.ProgramEdgeRefinement
open LeanSVM.Compiler.ProgramBlockRefinement LeanSVM.Compiler.ProgramCallRefinement
open LeanSVM.Compiler.ProgramEndToEnd LeanSVM.Compiler.MachineReplay

/-! ### Emission only appends -/

def Extends (a b : Array Insn) : Prop := a.toList <+: b.toList

theorem ext_refl (a : Array Insn) : Extends a a := List.prefix_refl _

theorem ext_trans {a b c : Array Insn} (h1 : Extends a b) (h2 : Extends b c) : Extends a c :=
  List.IsPrefix.trans h1 h2

theorem ext_push {o x : Array Insn} (i : Insn) (h : Extends o x) : Extends o (x.push i) := by
  unfold Extends at *
  rw [Array.toList_push]
  exact h.trans (List.prefix_append _ _)

theorem ext_const {o x : Array Insn} (r : Reg) (v : UInt64) (h : Extends o x) :
    Extends o (emitConst64 r v x) := by
  unfold emitConst64
  repeat' split
  all_goals exact ext_push _ h

theorem ext_load {o x : Array Insn} (ls : LocTable) (v : VReg) (r : Reg)
    (h : Extends o x) : Extends o (loadVRegL ls v r x).2 := by
  unfold loadVRegL
  split
  · exact h
  · exact ext_push _ h
  · exact ext_const _ _ h

theorem ext_store {o x : Array Insn} (ls : LocTable) (v : VReg) (r : Reg)
    (h : Extends o x) : Extends o (storeVRegL ls v r x) := by
  unfold storeVRegL
  repeat' split
  all_goals first
    | exact h
    | exact ext_push _ h

theorem ext_moves {o x : Array Insn} (m : Array (Loc × Loc)) (c t : Reg) (h : Extends o x) :
    Extends o (emitParallelLocMoves m c t x) := by
  rw [emitParallelLocMoves_append]
  unfold Extends at *
  rw [Array.toList_append]
  exact h.trans (List.prefix_append _ _)

theorem ext_single {o x : Array Insn} (d src : Loc) (t : Reg) (h : Extends o x) :
    Extends o (emitSingleLocMove d src t x) := by
  unfold emitSingleLocMove
  repeat' first
    | assumption
    | apply ext_push
    | apply ext_const
    | split

theorem ext_scale {o x : Array Insn} (sz : MemSize) (r : Reg) (h : Extends o x) :
    Extends o (emitRodataScale sz r x) := by
  unfold emitRodataScale
  repeat' split
  all_goals first
    | exact h
    | exact ext_push _ h

local macro "ext_tac" : tactic => `(tactic| repeat' first
  | assumption
  | apply ext_push
  | apply ext_const
  | apply ext_load
  | apply ext_store
  | apply ext_moves
  | apply ext_scale
  | split
  | dsimp only)

theorem ext_stmt {o x : Array Insn} (f : Func) (ls : LocTable) (s : Stmt) (c : Nat)
    (h : Extends o x) : Extends o (emitStmtL f ls s c x).1 := by
  unfold emitStmtL emitStmtWith
  cases s
  all_goals dsimp only
  all_goals ext_tac

theorem forIn_inv {α β : Type} (P : β → Prop) (g : α → β → Id (ForInStep β))
    (h : ∀ a b, P b → P (ForInStep.value (g a b))) :
    ∀ (l : List α) (b : β), P b → P (forIn (m := Id) l b g) := by
  intro l
  induction l with
  | nil => exact fun _ hb => hb
  | cons a rest ih =>
    intro b hb
    have hv := h a b hb
    rw [List.forIn_cons]
    show P (match g a b with
      | .done b' => b'
      | .yield b' => forIn (m := Id) rest b' g)
    cases hg : g a b with
    | done b' =>
      rw [hg] at hv
      exact hv
    | yield b' =>
      rw [hg] at hv
      exact ih b' hv

/-! ### Blocks -/

abbrev St := Array Insn × Nat

def headL (f : Func) (ls : LocTable) (b : Block) (s : St) : St :=
  emitHeadWith f (getLocL ls) (loadVRegL ls) (storeVRegL ls) (callArgMovesL ls) b s

def termL (f : Func) (ls : LocTable) (find : BlockId → Option Block) (t : Term)
    (next : Option BlockId) (s : St) : St :=
  emitTermWith f (getLocL ls) (loadVRegL ls) find t next s

def blocksL (f : Func) (ls : LocTable) (find : BlockId → Option Block)
    (l : List Block) (s : St) : St :=
  emitBlocksWith f (getLocL ls) (loadVRegL ls) (storeVRegL ls) (callArgMovesL ls) find l s

/-- The blocks `l`, the last one told that `after` follows it. -/
def walkTo (f : Func) (ls : LocTable) (find : BlockId → Option Block)
    (after : Option BlockId) : List Block → St → St
  | [], s => s
  | b :: rest, s =>
    walkTo f ls find after rest
      (termL f ls find b.term ((rest.head?.map (·.id)).or after) (headL f ls b s))

theorem blocksL_cons (f : Func) (ls : LocTable) (find : BlockId → Option Block)
    (b : Block) (rest : List Block) (s : St) :
    blocksL f ls find (b :: rest) s =
      blocksL f ls find rest
        (termL f ls find b.term (rest.head?.map (·.id)) (headL f ls b s)) := rfl

theorem blocksL_split (f : Func) (ls : LocTable) (find : BlockId → Option Block)
    (b : Block) (post : List Block) (pre : List Block) (s : St) :
    blocksL f ls find (pre ++ b :: post) s =
      blocksL f ls find (b :: post) (walkTo f ls find (some b.id) pre s) := by
  induction pre generalizing s with
  | nil => rfl
  | cons a rest ih =>
    have hn : ((rest ++ b :: post).head?.map (·.id)) =
        (rest.head?.map (·.id)).or (some b.id) := by
      cases rest
      all_goals rfl
    rw [List.cons_append, blocksL_cons, hn, ih]
    rfl

theorem ext_head {o : Array Insn} (f : Func) (ls : LocTable) (b : Block) (s : St)
    (h : Extends o (s.1.push (.label (blkLabel f b.id)))) : Extends o (headL f ls b s).1 := by
  unfold headL emitHeadWith
  simp only [Id.run, bind, pure, ← Array.forIn_toList]
  split
  all_goals
    refine forIn_inv (fun r : Array Insn × Nat => Extends o r.1) _ ?_ _ _ ?_
    · intro a r hr
      exact ext_stmt f ls a r.2 hr
  · exact ext_moves _ _ _ h
  · exact h

theorem ext_edge {o x : Array Insn} (ls : LocTable) (find : BlockId → Option Block)
    (t : BlockId) (args : Array VReg) (h : Extends o x) :
    Extends o (emitEdgeMovesWith (getLocL ls) find t args x) := by
  unfold emitEdgeMovesWith
  split
  · exact h
  · dsimp only
    split
    · exact h
    · exact ext_moves _ _ _ h

theorem ext_term {o : Array Insn} (f : Func) (ls : LocTable)
    (find : BlockId → Option Block) (t : Term) (next : Option BlockId) (s : St)
    (h : Extends o s.1) : Extends o (termL f ls find t next s).1 := by
  unfold termL emitTermWith
  cases t
  all_goals simp only [Id.run, pure]
  all_goals repeat' first
    | assumption
    | apply ext_push
    | apply ext_load
    | apply ext_edge
    | apply ext_single
    | split
    | dsimp only

theorem ext_block {o : Array Insn} (f : Func) (ls : LocTable)
    (find : BlockId → Option Block) (b : Block) (next : Option BlockId) (s : St)
    (h : Extends o (s.1.push (.label (blkLabel f b.id)))) :
    Extends o (termL f ls find b.term next (headL f ls b s)).1 :=
  ext_term f ls find _ _ _ (ext_head f ls b s h)

theorem ext_blocks {o : Array Insn} (f : Func) (ls : LocTable)
    (find : BlockId → Option Block) (l : List Block) (s : St) (h : Extends o s.1) :
    Extends o (blocksL f ls find l s).1 := by
  induction l generalizing s with
  | nil => exact h
  | cons b rest ih =>
    rw [blocksL_cons]
    exact ih _ (ext_block f ls find b _ s (ext_push _ h))

/-! ### A function with one terminator replaced -/

theorem edge_congr (getL : VReg → Loc) (F G : BlockId → Option Block)
    (h : ∀ t, (F t).map (·.params) = (G t).map (·.params)) :
    isNoopEdgeWith getL F = isNoopEdgeWith getL G ∧
      emitEdgeMovesWith getL F = emitEdgeMovesWith getL G := by
  constructor
  · funext t args
    have ht := h t
    unfold isNoopEdgeWith
    cases hF : F t
    all_goals
      cases hG : G t
      all_goals simp_all
  · funext t args out
    have ht := h t
    unfold emitEdgeMovesWith
    cases hF : F t
    all_goals
      cases hG : G t
      all_goals simp_all

theorem walkTo_congr (f : Func) (ls : LocTable) (F G : BlockId → Option Block)
    (h : ∀ t, (F t).map (·.params) = (G t).map (·.params)) (after : Option BlockId)
    (l : List Block) (s : St) : walkTo f ls F after l s = walkTo f ls G after l s := by
  have ht : termL f ls F = termL f ls G := by
    funext t next st
    unfold termL emitTermWith
    rw [(edge_congr (getLocL ls) F G h).1, (edge_congr (getLocL ls) F G h).2]
  induction l generalizing s with
  | nil => rfl
  | cons b rest ih =>
    simp only [walkTo, ht]
    exact ih _

def findIn (l : List Block) : BlockId → Option Block :=
  fun t => ((l.map (fun b => (b.id, b))).reverse).lookup t

theorem lookup_params (g : Block → Block) (hid : ∀ b, (g b).id = b.id)
    (hp : ∀ b, (g b).params = b.params) (t : BlockId) (l : List Block) :
    (((l.map g).map (fun b => (b.id, b))).lookup t).map (·.params) =
      ((l.map (fun b => (b.id, b))).lookup t).map (·.params) := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, List.lookup_cons, hid]
    cases t == b.id
    · exact ih
    · simp [hp]

theorem findIn_params (g : Block → Block) (hid : ∀ b, (g b).id = b.id)
    (hp : ∀ b, (g b).params = b.params) (l : List Block) (t : BlockId) :
    (findIn l t).map (·.params) = (findIn (l.map g) t).map (·.params) := by
  unfold findIn
  rw [← List.map_reverse, ← List.map_reverse, ← List.map_reverse]
  exact (lookup_params g hid hp t l.reverse).symm

theorem generate_eq (f : Func) (blocks : Array Block) (ls : LocTable) :
    generateFuncCodeL f blocks ls = (blocksL f ls (findIn blocks.toList) blocks.toList (#[], 0)).1 :=
  rfl

/-- `findIn`, from the blocks by their numbers. -/
def findInL (l : List Block) : BlockId → Option Block := findBlockL l.reverse

theorem findInL_eq (l : List Block) : findInL l = findIn l := by
  funext t
  rw [findInL, findBlockL_eq, findIn, ← List.map_reverse]
  generalize l.reverse = r
  unfold findBlock?
  induction r with
  | nil => rfl
  | cons b bs ih =>
    rw [List.find?_cons, List.map_cons, List.lookup_cons, ih]
    by_cases h : t = b.id
    · subst h
      simp
    · simp only [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

/-! ### The terminator position -/

/-- No label of `code` occurs twice (what `checkLabels` gives). -/
def Unique (code : Array Insn) : Prop :=
  ∀ (i j : Nat) (n : String),
    code.toList[i]? = some (.label n) → code.toList[j]? = some (.label n) → i = j

theorem unique_of_checkLabels (whole code : Array Insn) (offset : Nat)
    (h : checkLabels whole code offset = true) : Unique code := by
  intro i j n hi hj
  have h1 : code[i]? = some (.label n) := by simpa using hi
  have h2 : code[j]? = some (.label n) := by simpa using hj
  have a := checkLabels_sound whole code offset h i n h1
  have b := checkLabels_sound whole code offset h j n h2
  rw [a] at b
  exact Nat.add_left_cancel (Option.some.inj b)

theorem findLabelList_at (n : String) (pre rest : List Insn) (h : Insn.label n ∉ pre) :
    findLabelList n (pre ++ .label n :: rest) = some pre.length := by
  induction pre with
  | nil => simp [findLabelList]
  | cons a t ih =>
    rw [List.mem_cons, not_or] at h
    have hr := ih h.2
    cases a
    case label m =>
      have hm : ¬ m = n := fun e => h.1 (by rw [e])
      simp [findLabelList, hr, hm]
    all_goals simp [findLabelList, hr]

theorem get_of_prefix {a b : List Insn} (h : a <+: b) (i : Nat) (x : Insn)
    (hx : a[i]? = some x) : b[i]? = some x := by
  obtain ⟨t, rfl⟩ := h
  have hi : i < a.length := (List.getElem?_eq_some_iff.mp hx).1
  rwa [List.getElem?_append_left hi]

def mark (id : BlockId) (blk : Block) : Block :=
  if blk.id == id then { blk with term := .unreach } else blk

theorem mark_id (id : BlockId) (b : Block) : (mark id b).id = b.id := by
  unfold mark
  split
  all_goals rfl

theorem mark_params (id : BlockId) (b : Block) : (mark id b).params = b.params := by
  unfold mark
  split
  all_goals rfl

theorem blockLabel_eq (f : Func) (id : BlockId) : blockLabel f id = blkLabel f id := rfl

/-- What the walk knows when it stands at `b`. -/
theorem termPc_at (f : Func) (ob : Array Block) (ls : LocTable) (pre post : List Block)
    (b : Block) (hsplit : ob.toList = pre ++ b :: post)
    (hpre : ∀ a ∈ pre, (a.id == b.id) = false) (hpost : ∀ a ∈ post, (a.id == b.id) = false)
    (hu : Unique (generateFuncCodeL f ob ls)) :
    let st := walkTo f ls (findIn ob.toList) (some b.id) pre (#[], 0)
    let h := (headL f ls b st).1
    termPcL f ob ls b = h.size ∧
      (generateFuncCodeL f ob ls).toList.take h.size =
        (markedCodeL f ob ls b).toList.take h.size := by
  intro st h
  have hcode : generateFuncCodeL f ob ls =
      (blocksL f ls (findIn ob.toList) post
        (termL f ls (findIn ob.toList) b.term (post.head?.map (·.id)) (headL f ls b st))).1 := by
    rw [generate_eq]
    conv =>
      lhs
      rw [show blocksL f ls (findIn ob.toList) ob.toList (#[], 0) =
      blocksL f ls (findIn ob.toList) (pre ++ b :: post) (#[], 0) by rw [← hsplit]]
    rw [blocksL_split, blocksL_cons]
  -- the marked function
  have hmapfix : ∀ l : List Block, (∀ a ∈ l, (a.id == b.id) = false) → l.map (mark b.id) = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a t ih =>
      have ha : mark b.id a = a := by simp [mark, hl a (List.mem_cons_self ..)]
      rw [List.map_cons, ha, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
  have hmb : mark b.id b = { b with term := .unreach } := by simp [mark]
  have hmarked : markedCodeL f ob ls b =
      (blocksL f ls (findIn (ob.toList.map (mark b.id))) post
        (termL f ls (findIn (ob.toList.map (mark b.id))) .unreach (post.head?.map (·.id))
          (headL f ls b st))).1 := by
    have h0 : markedCodeL f ob ls b = generateFuncCodeL f (ob.map (mark b.id)) ls := rfl
    have hl : (ob.map (mark b.id)).toList = pre ++ mark b.id b :: post := by
      rw [Array.toList_map, hsplit, List.map_append, List.map_cons, hmapfix pre hpre,
        hmapfix post hpost]
    have hst : walkTo f ls (findIn (ob.toList.map (mark b.id))) (some b.id) pre (#[], 0) = st :=
      (walkTo_congr f ls _ _
        (findIn_params (mark b.id) (mark_id b.id) (mark_params b.id) ob.toList) _ _ _).symm
    rw [h0, generate_eq]
    have hf : findIn (ob.map (mark b.id)).toList = findIn (ob.toList.map (mark b.id)) := by
      rw [Array.toList_map]
    rw [hf, hl]
    have hid : (mark b.id b).id = b.id := mark_id b.id b
    rw [blocksL_split, hid, hst, blocksL_cons, hmb]
    rfl
  -- both extend the head
  have hhc : Extends h (generateFuncCodeL f ob ls) := by
    rw [hcode]
    exact ext_blocks _ _ _ _ _ (ext_term _ _ _ _ _ _ (ext_refl h))
  have h2 : (termL f ls (findIn (ob.toList.map (mark b.id))) .unreach (post.head?.map (·.id))
      (headL f ls b st)).1 = (h.push (.alu64Imm .mov .r0 1)).push .exit := rfl
  have hhm : Extends ((h.push (.alu64Imm .mov .r0 1)).push .exit) (markedCodeL f ob ls b) := by
    rw [hmarked]
    refine ext_blocks _ _ _ _ _ ?_
    rw [h2]
    exact ext_refl _
  have hhm' : Extends h (markedCodeL f ob ls b) :=
    ext_trans (ext_push _ (ext_push _ (ext_refl h))) hhm
  refine ⟨?_, ?_⟩
  rotate_left
  · have e1 := List.prefix_iff_eq_take.mp hhc
    have e2 := List.prefix_iff_eq_take.mp hhm'
    rw [Array.length_toList] at e1 e2
    rw [← e1, ← e2]
  have hdrop : ob.toList.dropWhile (fun blk => blk.id != b.id) = b :: post := by
    rw [hsplit, List.dropWhile_append_of_pos (fun a ha => by simp [bne, hpre a ha]),
      List.dropWhile_cons_of_neg (by simp)]
  unfold termPcL termPcOfL
  rw [hdrop]
  cases post with
  | nil =>
    have hm : markedCodeL f ob ls b = (h.push (.alu64Imm .mov .r0 1)).push .exit := by
      rw [hmarked]
      exact h2
    dsimp only
    rw [hm, Array.size_push, Array.size_push]
    omega
  | cons nb rest =>
    dsimp only
    have hlab : Extends (((h.push (.alu64Imm .mov .r0 1)).push .exit).push
        (.label (blockLabel f nb.id))) (markedCodeL f ob ls b) := by
      rw [hmarked, blocksL_cons]
      refine ext_blocks _ _ _ _ _ (ext_block _ _ _ _ _ _ ?_)
      rw [h2]
      exact ext_refl _
    have hnot : Insn.label (blockLabel f nb.id) ∉ h.toList := by
      intro hmem
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hmem
      have hilt : i < h.toList.length := (List.getElem?_eq_some_iff.mp hi).1
      let full := (termL f ls (findIn ob.toList) b.term (some nb.id) (headL f ls b st)).1
      have hfull : Extends h full := ext_term _ _ _ _ _ _ (ext_refl h)
      have hnext : Extends (full.push (.label (blockLabel f nb.id)))
          (generateFuncCodeL f ob ls) := by
        rw [hcode, blocksL_cons]
        exact ext_blocks _ _ _ _ _ (ext_block _ _ _ _ _ _ (ext_refl _))
      have hj : (generateFuncCodeL f ob ls).toList[full.toList.length]? =
          some (.label (blockLabel f nb.id)) := by
        refine get_of_prefix hnext _ _ ?_
        rw [Array.toList_push, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      have hij := hu i full.toList.length _ (get_of_prefix hhc i _ hi) hj
      have hle := List.IsPrefix.length_le hfull
      omega
    have hfind : findLabelIdx (markedCodeL f ob ls b) (blockLabel f nb.id) = some (h.size + 2) := by
      obtain ⟨t, ht⟩ := hlab
      have hl : (markedCodeL f ob ls b).toList =
          (h.toList ++ [.alu64Imm .mov .r0 1, .exit]) ++ .label (blockLabel f nb.id) :: t := by
        rw [← ht]
        simp
      unfold findLabelIdx
      rw [hl, findLabelList_at]
      · simp
      · simp [hnot]
    rw [hfind]
    simp

/-! ### The walk -/

/-- What the walk reads from an array of instructions. -/
structure View where
  get : Nat → Option Insn
  find : String → Option Nat
  size : Nat

/-- The array read as the checks define it. -/
def View.ofArray (code : Array Insn) : View :=
  ⟨fun i => code[i]?, findLabelIdx code, code.size⟩

/-- The same through a tree and a label table, which the kernel reads in less than linear time. -/
def View.fast (code : Array Insn) : View :=
  let tree := CodeTree.build 10 code.toList
  let table := ElfReplay.LabelTree.ofLabels (CodeTree.labelsFrom 0 code.toList)
  ⟨fun i => tree.get i, table.lookup, code.size⟩

theorem View.fast_eq (code : Array Insn) : View.fast code = View.ofArray code := by
  have hget : (fun i => (CodeTree.build 10 code.toList).get i) = fun i => code[i]? := by
    funext i
    rw [CodeTree.get_build, Array.getElem?_toList]
  have hfind : (ElfReplay.LabelTree.ofLabels (CodeTree.labelsFrom 0 code.toList)).lookup = findLabelIdx code := by
    funext name
    exact (ElfReplay.LabelTree.lookup_ofLabels _ name).trans (CodeTree.findIn_labelsOf code name)
  simp only [View.fast, View.ofArray, hget, hfind]

/-- The checks of one block, given its compare counter and terminator position. -/
def blockOk (prog : Program) (whole code : View) (f : Func) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : LocTable)
    (bEquiv noDup : Bool) (offset : Nat) (b : Block) (c tpc : Nat) : Bool :=
  let L := blockCodeL f ls b c
  let a := bodyPcLWith whole.find whole.size f ls offset b
  let opCode := operandCodeL ls b.term
  let dpc := tpc + opCode.length
  decide (c ≤ code.size) &&
  decide (a + L.length = offset + tpc) &&
  checkPlacedWith whole.get (fun i => L.toArray[i]?) L.toArray.size a &&
  checkLabelsWith whole.find (fun i => L.toArray[i]?) L.toArray.size a &&
  checkOwnBlockL prog f total outCert ls b &&
  checkDataRefinementLWith f code.find total inCert outCert ls b &&
  bEquiv && noDup &&
  (findBlockL f.blocks.toList b.id == some b) &&
  checkPathWith code.get code.find (code.size + 1) tpc opCode dpc &&
  (termArms b.term).all (checkArmAtLWith code.get code.find code.size f ls b dpc) &&
  (match b.term with
   | .ret _ | .retTagWord _ _ => decide (code.get dpc = some .exit)
   | .unreach => false
   | _ => true)

def walk (prog : Program) (whole code : View) (f : Func) (ob : Array Block) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : LocTable)
    (bEquiv noDup : Bool) (offset : Nat) (after : Option BlockId) : List Block → St → Bool
  | [], _ => true
  | b :: rest, st =>
    let h := headL f ls b st
    blockOk prog whole code f total inCert outCert ls bEquiv noDup offset b st.2 h.1.size &&
    walk prog whole code f ob total inCert outCert ls bEquiv noDup offset after rest
      (termL f ls (findIn ob.toList) b.term ((rest.head?.map (·.id)).or after) h)

theorem ids_apart (ob pre post : List Block) (b : Block) (h : ob = pre ++ b :: post)
    (hn : listNoDup (ob.map (·.id)) = true) :
    (∀ a ∈ pre, (a.id == b.id) = false) ∧ (∀ a ∈ post, (a.id == b.id) = false) := by
  subst h
  induction pre with
  | nil =>
    refine ⟨fun _ h => (nomatch h), fun a ha => ?_⟩
    simp only [List.nil_append, List.map_cons, listNoDup, Bool.and_eq_true,
      Bool.not_eq_true'] at hn
    cases hc : a.id == b.id with
    | false => rfl
    | true =>
      have : (post.map (·.id)).contains b.id = true := by
        rw [List.contains_iff_mem, ← eq_of_beq hc]
        exact List.mem_map_of_mem ha
      rw [this] at hn
      exact (nomatch hn.1)
  | cons x t ih =>
    simp only [List.cons_append, List.map_cons, listNoDup, Bool.and_eq_true,
      Bool.not_eq_true'] at hn
    have r := ih hn.2
    refine ⟨fun a ha => ?_, r.2⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · cases hc : a.id == b.id with
      | false => rfl
      | true =>
        have : ((t ++ b :: post).map (·.id)).contains a.id = true := by
          rw [List.contains_iff_mem, eq_of_beq hc]
          exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_cons_self ..))
        rw [this] at hn
        exact (nomatch hn.1)
    · exact r.1 a ha

theorem walkTo_snoc (f : Func) (ls : LocTable) (find : BlockId → Option Block)
    (b : Block) (after : Option BlockId) (pre : List Block) (s : St) :
    walkTo f ls find after (pre ++ [b]) s =
      termL f ls find b.term after (headL f ls b (walkTo f ls find (some b.id) pre s)) := by
  induction pre generalizing s with
  | nil => rfl
  | cons a rest ih =>
    have hn : (((rest ++ [b]).head?.map (·.id)).or after) =
        (rest.head?.map (·.id)).or (some b.id) := by
      cases rest
      all_goals rfl
    simp only [List.cons_append, walkTo]
    rw [hn, ih]

/-- The walk checks the calls of every block. -/
theorem calls_of_walk {prog : Program} {whole code : View} {f : Func} {ob : Array Block} {total : Nat}
    {inCert outCert : List (BlockId × List VReg)} {ls : LocTable} {bEquiv noDup : Bool} {offset : Nat}
    {after : Option BlockId} (l : List Block) (st : St)
    (h : walk prog whole code f ob total inCert outCert ls bEquiv noDup offset after l st = true) :
    ∀ b ∈ l, checkOwnBlockL prog f total outCert ls b = true := by
  induction l generalizing st with
  | nil => exact fun _ hb => (nomatch hb)
  | cons b rest ih =>
    have hw := Bool.and_eq_true_iff.mp h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have hb := hw.1
      unfold blockOk at hb
      simp only [Bool.and_eq_true] at hb
      exact hb.1.1.1.1.1.1.1.2
    · exact ih _ hw.2 x hx

theorem blocks_of_walk (prog : Program) (whole : Array Insn) (f : Func) (ob : Array Block)
    (total : Nat) (inCert outCert : List (BlockId × List VReg)) (ls : LocTable)
    (bEquiv : Bool) (offset : Nat)
    (hn : listNoDup (ob.toList.map (·.id)) = true)
    (hcalls : ∀ b ∈ ob.toList, checkBlockWithCallsL prog f ob total outCert ls b = true)
    (hu : Unique (generateFuncCodeL f ob ls)) (rest pre : List Block)
    (hsplit : ob.toList = pre ++ rest) (st : St)
    (hst : st = walkTo f ls (findIn ob.toList) (rest.head?.map (·.id)) pre (#[], 0))
    (hw : walk prog (.ofArray whole) (.ofArray (generateFuncCodeL f ob ls)) f ob total inCert outCert
      ls bEquiv (listNoDup (ob.toList.map (·.id))) offset none rest st = true) :
    ∀ b ∈ rest, checkBlockReplayFast prog whole f ob total inCert outCert ls
      (generateFuncCodeL f ob ls) bEquiv (listNoDup (ob.toList.map (·.id))) offset b = true := by
  induction rest generalizing pre st with
  | nil => exact fun _ h => (nomatch h)
  | cons b t ih =>
    have hw' := Bool.and_eq_true_iff.mp hw
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have hst' : st = walkTo f ls (findIn ob.toList) (some x.id) pre (#[], 0) := hst
      have hap := ids_apart ob.toList pre t x hsplit hn
      have hpc := termPc_at f ob ls pre t x hsplit hap.1 hap.2 hu
      rw [← hst'] at hpc
      obtain ⟨htpc, htake⟩ := hpc
      have hb := hw'.1
      unfold blockOk View.ofArray at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hb
      unfold checkBlockReplayFast
      simp only [Bool.and_eq_true]
      refine ⟨⟨?_, hcalls x (hsplit ▸ List.mem_append_right _ (List.mem_cons_self ..))⟩, ?_⟩
      · unfold findBlockCounterL
        rw [List.find?_isSome]
        refine ⟨st.2, List.mem_append_right _ (List.mem_range.mpr (Nat.lt_succ_of_le h1)), ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        rw [htpc]
        exact ⟨⟨h2, h3⟩, h4⟩
      · unfold checkEdgeRefinementL emittedChecksAtL
        have htpc' : termPcOfL f ob x (markedCodeL f ob ls x) = (headL f ls x st).1.size := htpc
        simp only [htpc', Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨h6, ⟨⟨⟨⟨⟨⟨h7, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, htake⟩⟩
    · have hs : ob.toList = (pre ++ [b]) ++ t := by
        rw [hsplit]
        simp
      refine ih (pre ++ [b]) hs _ ?_ hw'.2 x hx
      rw [walkTo_snoc, hst, Option.or_none]
      rfl

/-- `checkFunctionReplayFast` with the blocks checked by one walk. -/
def checkFunctionWalk (prog : Program) (whole : Array Insn)
    (func fcFunc : Func) (ob : Array Block) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : LocTable)
    (offset : Nat) : Bool :=
  let code := generateFuncCodeL fcFunc ob ls
  let bEquiv := blocksLookupEquiv fcFunc.blocks.toList ob.toList
  let noDup := listNoDup (ob.toList.map (·.id))
  decide (fcFunc.name = func.name) &&
  decide (fcFunc.labelPrefix = func.labelPrefix) &&
  decide (fcFunc.params = func.params) &&
  blocksLookupEquiv fcFunc.blocks.toList func.blocks.toList &&
  decide (fcFunc.stackAllocBytes = func.stackAllocBytes) &&
  validateFuncRefinementFullL prog.helpers.toList func ob total ls inCert outCert &&
  decide (generateFuncCodeL func ob ls = code) &&
  (if func.isEntry then checkEntryPrologueL fcFunc code ls
   else checkHelperPrologueL fcFunc total code ls) &&
  checkParametersL fcFunc total ls &&
  checkPlacedWith (View.fast whole).get (View.fast code).get (View.fast code).size offset &&
  checkLabelsWith (View.fast whole).find (View.fast code).get (View.fast code).size offset &&
  fcFunc.blocks.toList.all (fun b => ob.toList.any (fun b' => decide (b = b'))) &&
  noDup &&
  walk prog (.fast whole) (.fast code) fcFunc ob total inCert outCert ls bEquiv noDup offset none
    ob.toList (#[], 0)

theorem checkFunctionReplayFast_of_walk (prog : Program) (whole : Array Insn)
    (func fcFunc : Func) (ob : Array Block) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : LocTable) (offset : Nat)
    (h : checkFunctionWalk prog whole func fcFunc ob total inCert outCert ls offset = true) :
    checkFunctionReplayFast prog whole func fcFunc ob total inCert outCert ls offset = true := by
  unfold checkFunctionWalk at h
  unfold checkFunctionReplayFast
  simp only [View.fast_eq] at h
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, hn⟩, hw⟩ := h
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, ?_⟩
  rw [List.all_eq_true]
  refine blocks_of_walk prog whole fcFunc ob total inCert outCert ls _ offset hn
    (blocks_of_own (calls_of_walk ob.toList (#[], 0) hw)) (unique_of_checkLabels whole _ offset h11) ob.toList [] rfl (#[], 0) rfl hw

/-- The walk, stated for a certificate's `FuncCertSpec`. -/
theorem checkFast_of_walk (s : FuncCertSpec) (prog : Program) (whole : Array Insn)
    (func : Func) (offset : Nat)
    (h : checkFunctionWalk prog whole func s.func s.orderedBlocks s.totalStackBytes s.inCert
      s.outCert s.locTable offset = true) :
    s.checkFast prog whole func offset = true :=
  checkFunctionReplayFast_of_walk _ _ _ _ _ _ _ _ _ _ h

/-! ### The walk in pieces

Each piece of a function's blocks is a theorem of its own, so that no declaration grows with the
function. A piece starts from the state the pieces before it reach. -/

theorem walk_append (prog : Program) (whole code : View) (f : Func) (ob : Array Block)
    (total : Nat) (inCert outCert : List (BlockId × List VReg)) (ls : LocTable)
    (bEquiv noDup : Bool) (offset : Nat) (pre post : List Block) (st : St)
    (hpre : walk prog whole code f ob total inCert outCert ls bEquiv noDup offset
      (post.head?.map (·.id)) pre st = true)
    (hpost : walk prog whole code f ob total inCert outCert ls bEquiv noDup offset none post
      (walkTo f ls (findIn ob.toList) (post.head?.map (·.id)) pre st) = true) :
    walk prog whole code f ob total inCert outCert ls bEquiv noDup offset none (pre ++ post) st =
      true := by
  induction pre generalizing st with
  | nil => exact hpost
  | cons b rest ih =>
    have hn : (((rest ++ post).head?.map (·.id)).or none) =
        (rest.head?.map (·.id)).or (post.head?.map (·.id)) := by
      cases rest
      all_goals simp
    have hsplit := Bool.and_eq_true_iff.mp hpre
    rw [List.cons_append, walk, hn]
    exact Bool.and_eq_true_iff.mpr ⟨hsplit.1, ih _ hsplit.2 hpost⟩

/-- The code of one function, cut out of the whole program. -/
def codeAt (whole : Array Insn) (offset size : Nat) : Array Insn :=
  ((whole.toList.drop offset).take size).toArray

theorem loadVRegL_appends (ls : LocTable) : EmitAppend.LoadAppends (loadVRegL ls) := by
  intro v r p a
  unfold loadVRegL
  split
  all_goals simp only [EmitAppend.push_append, EmitAppend.emitConst64_append]

theorem storeVRegL_appends (ls : LocTable) : EmitAppend.StoreAppends (storeVRegL ls) := by
  intro v r p a
  unfold storeVRegL
  repeat' split
  all_goals simp only [EmitAppend.push_append]

theorem headL_append (f : Func) (ls : LocTable) (b : Block) (pre : Array Insn) (c : Nat) :
    headL f ls b (pre, c) = (pre ++ (headL f ls b (#[], c)).1, (headL f ls b (#[], c)).2) := by
  have h := EmitAppend.emitHeadWith_append f (getLocL ls) (callArgMovesL ls) (loadVRegL_appends ls)
    (storeVRegL_appends ls) b pre #[] c
  rwa [Array.append_empty] at h

theorem termL_append (f : Func) (ls : LocTable) (find : BlockId → Option Block) (t : Term)
    (next : Option BlockId) (pre a : Array Insn) (c : Nat) :
    termL f ls find t next (pre ++ a, c) =
      (pre ++ (termL f ls find t next (a, c)).1, (termL f ls find t next (a, c)).2) :=
  EmitAppend.emitTermWith_append f (getLocL ls) find (loadVRegL_appends ls) t next pre a c

/-- What follows `code` in a list that starts with it. -/
def after? : List Insn → List Insn → Option (List Insn)
  | [], rest => some rest
  | _ :: _, [] => none
  | x :: xs, y :: ys => if x = y then after? xs ys else none

theorem append_of_after? {code all rest : List Insn} (h : after? code all = some rest) : all = code ++ rest := by
  induction code generalizing all with
  | nil => exact Option.some.inj h
  | cons x xs ih =>
    cases all with
    | nil => exact (nomatch h)
    | cons y ys =>
      unfold after? at h
      split at h
      · rename_i hxy
        rw [ih h, hxy]
        rfl
      · exact (nomatch h)

/-- `code` is the code of the blocks `l`, one block after the other. The code of each block is generated by itself
    and compared with the next part of `code`: the kernel copies an array on each push, so that the code of a
    whole function costs it the square of its length. -/
def codeOfBlocks (f : Func) (ls : LocTable) (find : BlockId → Option Block) :
    List Block → Nat → List Insn → Bool
  | [], _, code => code.isEmpty
  | b :: rest, c, code =>
    let t := termL f ls find b.term (rest.head?.map (·.id)) (headL f ls b (#[], c))
    match after? t.1.toList code with
    | none => false
    | some code => codeOfBlocks f ls find rest t.2 code

theorem blocksL_of_codeOfBlocks {f : Func} {ls : LocTable} {find : BlockId → Option Block} (l : List Block)
    (c : Nat) (code : List Insn) (h : codeOfBlocks f ls find l c code = true) (pre : Array Insn) :
    (blocksL f ls find l (pre, c)).1.toList = pre.toList ++ code := by
  induction l generalizing c code pre with
  | nil =>
    rw [List.isEmpty_iff.mp h, List.append_nil]
    rfl
  | cons b rest ih =>
    unfold codeOfBlocks at h
    dsimp only at h
    split at h
    · exact (nomatch h)
    · rename_i code' hcode
      rw [blocksL_cons, headL_append, termL_append, ih _ _ h, append_of_after? hcode, Array.toList_append,
        List.append_assoc]

/-- The function's code, read from the whole program, is the code generated for it. -/
def checkFrameCode (s : FuncCertSpec) (whole : Array Insn) (offset size : Nat) : Bool :=
  codeOfBlocks s.func s.locTable (findInL s.orderedBlocks.toList) s.orderedBlocks.toList 0
    (codeAt whole offset size).toList

theorem code_of_checkFrameCode {s : FuncCertSpec} {whole : Array Insn} {offset size : Nat}
    (h : checkFrameCode s whole offset size = true) :
    generateFuncCodeL s.func s.orderedBlocks s.locTable = codeAt whole offset size := by
  rw [generate_eq, ← findInL_eq]
  exact Array.toList_inj.mp ((blocksL_of_codeOfBlocks _ _ _ h #[]).trans (List.nil_append _))

/-- The size of a function's code follows from the comparison with the program, so it is not generated again to
    be counted. -/
theorem size_of_checkFrameCode (s : FuncCertSpec) (whole : Array Insn) (offset size : Nat)
    (h : checkFrameCode s whole offset size = true) (hs : (codeAt whole offset size).size = size) :
    (generateFuncCodeWithAlloc s.toFuncCert.func s.toFuncCert.alloc).size = size := by
  rw [s.code_eq_codeL]
  exact (congrArg Array.size (code_of_checkFrameCode h)).trans hs

/-- Each block of `a` is the block with its number in `b`. A certificate leaves the comparison to the kernel's own
    equality: a decision walks both blocks to their last register, and takes memory for each step. -/
structure BlocksIn (a b : List Block) : Prop where
  same : a.map (fun x => findBlockL b x.id) = a.map some

theorem BlocksIn.find {a b : List Block} (h : BlocksIn a b) :
    ∀ x ∈ a, (findBlockL b x.id == some x) = true := by
  intro x hx
  rw [List.map_inj_left.mp h.same x hx]
  exact BEq.rfl

theorem BlocksIn.equiv {a b : List Block} (h : BlocksIn a b) (h' : BlocksIn b a) (hl : a.length = b.length) :
    blocksLookupEquiv a b = true := by
  unfold blocksLookupEquiv
  rw [← findBlockL_eq]
  simp only [Bool.and_eq_true, List.all_eq_true]
  exact ⟨⟨beq_iff_eq.mpr hl, h.find⟩, h'.find⟩

theorem BlocksIn.refl_of {a b : List Block} (h : BlocksIn a b) : BlocksIn a a := by
  refine ⟨List.map_inj_left.mpr fun x hx => ?_⟩
  have hx' := List.map_inj_left.mp h.same x hx
  rw [findBlockL_eq] at hx' ⊢
  unfold findBlock? at hx' ⊢
  cases hc : a.find? fun c => c.id == x.id with
  | none => exact absurd (List.find?_eq_none.mp hc x hx) (by simp)
  | some c =>
    have hid : c.id = x.id := by simpa using List.find?_some hc
    have hc' := List.map_inj_left.mp h.same c (List.mem_of_find?_eq_some hc)
    rw [findBlockL_eq, hid] at hc'
    exact hc'.symm.trans hx'

theorem BlocksIn.any {a b : List Block} (h : BlocksIn a b) :
    a.all (fun x => b.any (fun y => decide (x = y))) = true := by
  refine List.all_eq_true.mpr fun x hx => List.any_eq_true.mpr ⟨x, ?_, decide_eq_true rfl⟩
  have hx' := List.map_inj_left.mp h.same x hx
  rw [findBlockL_eq] at hx'
  exact List.mem_of_find?_eq_some hx'

/-- What `validateFuncRefinementFullL` asks of the function as a whole, without the comparison of the blocks. -/
def checkFrameHead (s : FuncCertSpec) : Bool :=
  (s.func.params.size ≤ 7) &&
  allocHeadL s.func s.orderedBlocks s.totalStackBytes s.locTable &&
  (s.orderedBlocks[0]?.map (·.id) == some 0) &&
  (match findBlockL s.orderedBlocks.toList 0 with
   | some b0 => b0.params.isEmpty && (lookupLiveL s.inCert 0).all (fun v => s.func.params.contains v)
   | none => false)

/-- What `validateFuncRefinementFullL` asks of one block. -/
def refineOk (s : FuncCertSpec) (prog : Program) (b : Block) : Bool :=
  allocBlockL s.func s.orderedBlocks.toList s.totalStackBytes s.locTable s.inCert s.outCert b &&
  refineBlockL prog.helpers.toList s.func s.totalStackBytes s.locTable s.inCert s.outCert b

/-- The `count` blocks from number `first` on pass `refineOk`. -/
def checkFrameBlocks (s : FuncCertSpec) (prog : Program) (first count : Nat) : Bool :=
  ((s.orderedBlocks.toList.drop first).take count).all (refineOk s prog)

/-- The blocks from number `first` on pass `refineOk`. -/
def BlocksRefine (s : FuncCertSpec) (prog : Program) (first : Nat) : Prop :=
  (s.orderedBlocks.toList.drop first).all (refineOk s prog) = true

theorem blocksRefine_piece {s : FuncCertSpec} {prog : Program} {first count : Nat}
    (h : checkFrameBlocks s prog first count = true) (hrest : BlocksRefine s prog (first + count)) :
    BlocksRefine s prog first := by
  unfold BlocksRefine at hrest ⊢
  rw [← List.take_append_drop count (s.orderedBlocks.toList.drop first), List.all_append, List.drop_drop]
  exact Bool.and_eq_true_iff.mpr ⟨h, hrest⟩

theorem blocksRefine_end {s : FuncCertSpec} {prog : Program} {first : Nat} (h : s.orderedBlocks.size ≤ first) :
    BlocksRefine s prog first := by
  unfold BlocksRefine
  rw [List.drop_of_length_le (Array.length_toList ▸ h)]
  rfl

/-- The function's code and labels are where the whole program has them. -/
def checkFramePlaced (whole : Array Insn) (offset size : Nat) : Bool :=
  let code := codeAt whole offset size
  checkPlacedWith (View.fast whole).get (View.fast code).get (View.fast code).size offset &&
  checkLabelsWith (View.fast whole).find (View.fast code).get (View.fast code).size offset

/-- The rest of what `checkFunctionWalk` checks apart from the blocks. -/
def checkFrameShape (s : FuncCertSpec) (whole : Array Insn) (offset size : Nat) : Bool :=
  let code := codeAt whole offset size
  let ls := s.locTable
  let total := s.totalStackBytes
  Nat.beq s.func.blocks.toList.length s.orderedBlocks.toList.length &&
  (if s.func.isEntry then checkEntryPrologueL s.func code ls
   else checkHelperPrologueL s.func total code ls) &&
  checkParametersL s.func total ls &&
  listNoDupBits (s.orderedBlocks.toList.map (·.id))

/-- The blocks from number `first` on, walked from `st`. -/
def blocksFrom (s : FuncCertSpec) (prog : Program) (whole : Array Insn) (offset size first : Nat)
    (st : St) : Bool :=
  walk prog (.fast whole) (.fast (codeAt whole offset size)) s.func s.orderedBlocks
    s.totalStackBytes s.inCert s.outCert s.locTable true true offset none
    (s.orderedBlocks.toList.drop first) st

/-- The `count` blocks from number `first` on pass, and take the walk from `st` to `st'`. -/
def pieceOk (s : FuncCertSpec) (prog : Program) (whole : Array Insn)
    (offset size first count : Nat) (st st' : St) : Bool :=
  let blocks := (s.orderedBlocks.toList.drop first).take count
  let after := (s.orderedBlocks.toList.drop (first + count)).head?.map (·.id)
  walk prog (.fast whole) (.fast (codeAt whole offset size)) s.func s.orderedBlocks
      s.totalStackBytes s.inCert s.outCert s.locTable true true offset after blocks st &&
    decide (walkTo s.func s.locTable (findIn s.orderedBlocks.toList) after blocks st = st')

theorem blocksFrom_piece {s : FuncCertSpec} {prog : Program} {whole : Array Insn}
    {offset size first count : Nat} {st st' : St}
    (h : pieceOk s prog whole offset size first count st st' = true)
    (hrest : blocksFrom s prog whole offset size (first + count) st' = true) :
    blocksFrom s prog whole offset size first st = true := by
  unfold pieceOk at h
  unfold blocksFrom at hrest ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hsplit : s.orderedBlocks.toList.drop first =
      (s.orderedBlocks.toList.drop first).take count ++
        s.orderedBlocks.toList.drop (first + count) := by
    rw [← List.drop_drop, List.take_append_drop]
  rw [hsplit]
  refine walk_append _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h.1 ?_
  rw [h.2]
  exact hrest

/-! ### The walk that keeps only the length of the code

The kernel copies an array on each push, so a walk that carries the code is quadratic in the function.
The emitters only append (`EmitAppend`): each block is emitted from the empty array. The certificate
proves its pieces with `pieceOk2`, which implies `pieceOk`. -/

/-- Each label of the code is found where it stands: no label is there twice. -/
def LabelsFound (find : String → Option Nat) (get : Nat → Option Insn) : Prop :=
  ∀ i name, get i = some (.label name) → find name = some i

/-- `blockOk` without a search for a label or for the block itself. The walk knows where the block's code must be; the block's
label is read just before that place, and the labels of the block are where the block's code is. -/
def blockOkAt (prog : Program) (whole code : View) (f : Func) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : LocTable)
    (bEquiv noDup : Bool) (offset : Nat) (b : Block) (c tpc : Nat) : Bool :=
  let L := blockCodeL f ls b c
  let a := Nat.sub (offset + tpc) L.length
  let opCode := operandCodeL ls b.term
  let dpc := tpc + opCode.length
  decide (c ≤ code.size) &&
  decide (L.length ≤ offset + tpc) &&
  (if b.id == 0 then Nat.beq (bodyPcLWith whole.find whole.size f ls offset b) a
    else match a with
      | 0 => false
      | k + 1 => decide (whole.get k = some (.label (blockLabel f b.id)))) &&
  checkPlacedWith whole.get (fun i => L.toArray[i]?) L.toArray.size a &&
  checkOwnBlockL prog f total outCert ls b &&
  checkDataRefinementLWith f code.find total inCert outCert ls b &&
  bEquiv && noDup &&
  checkPathWith code.get code.find (code.size + 1) tpc opCode dpc &&
  (termArms b.term).all (checkArmAtLWith code.get code.find code.size f ls b dpc) &&
  (match b.term with
   | .ret _ | .retTagWord _ _ => decide (code.get dpc = some .exit)
   | .unreach => false
   | _ => true)

theorem blockOk_of_blockOkAt {prog : Program} {whole code : View} {f : Func} {total : Nat}
    {inCert outCert : List (BlockId × List VReg)} {ls : LocTable}
    {bEquiv noDup : Bool} {offset : Nat} {b : Block} {c tpc : Nat}
    (found : LabelsFound whole.find whole.get)
    (hfind : (findBlockL f.blocks.toList b.id == some b) = true)
    (h : blockOkAt prog whole code f total inCert outCert ls bEquiv noDup offset b c tpc = true) :
    blockOk prog whole code f total inCert outCert ls bEquiv noDup offset b c tpc = true := by
  unfold blockOkAt at h
  unfold blockOk
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, hlen⟩, hat⟩, hplaced⟩, hcalls⟩, hdata⟩, hb⟩, hn⟩, hpath⟩, harms⟩, hterm⟩ := h
  have hlen := of_decide_eq_true hlen
  have ha : bodyPcLWith whole.find whole.size f ls offset b
      = Nat.sub (offset + tpc) (blockCodeL f ls b c).length := by
    by_cases h0 : (b.id == 0) = true
    · rw [ite_eq_left h0] at hat
      exact Nat.eq_of_beq_eq_true hat
    · rw [ite_eq_right h0] at hat
      split at hat
      · exact absurd hat Bool.false_ne_true
      · rename_i k hk
        unfold bodyPcLWith
        rw [ite_eq_right h0, found _ _ (of_decide_eq_true hat), hk]
        rfl
  rw [ha]
  have hlabels : checkLabelsWith whole.find (fun i => (blockCodeL f ls b c).toArray[i]?)
      (blockCodeL f ls b c).toArray.size
      (Nat.sub (offset + tpc) (blockCodeL f ls b c).length) = true := by
    unfold checkLabelsWith
    refine List.all_eq_true.mpr fun i hi => ?_
    have hat := of_decide_eq_true (List.all_eq_true.mp hplaced i hi)
    split
    · rename_i name hname
      exact decide_eq_true (found _ _ (hat.trans hname))
    · rfl
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc, decide_eq_true (by simp only [Nat.sub_eq]; omega)⟩, hplaced⟩, hlabels⟩, hcalls⟩, hdata⟩,
    hb⟩, hn⟩, hfind⟩, hpath⟩, harms⟩, hterm⟩

/-- `walk` from a code of length `st.1` and counter `st.2`, which must end at `last`. -/
def walk2 (prog : Program) (whole code : View) (f : Func) (ob : Array Block) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : LocTable)
    (bEquiv noDup : Bool) (offset : Nat) (after : Option BlockId) (last : Nat × Nat) :
    List Block → Nat × Nat → Bool
  | [], st => Nat.beq st.1 last.1 && Nat.beq st.2 last.2
  | b :: rest, st =>
    let h := headL f ls b (#[], st.2)
    blockOkAt prog whole code f total inCert outCert ls bEquiv noDup offset b st.2
      (Nat.add st.1 h.1.size) &&
    (let t := termL f ls (findInL ob.toList) b.term ((rest.head?.map (·.id)).or after) h
     walk2 prog whole code f ob total inCert outCert ls bEquiv noDup offset after last rest
       (Nat.add st.1 t.1.size, t.2))

theorem walk_of_walk2 (prog : Program) (whole code : View) (f : Func) (ob : Array Block) (total : Nat)
    (inCert outCert : List (BlockId × List VReg)) (ls : LocTable)
    (bEquiv noDup : Bool) (offset : Nat) (after : Option BlockId) (last : Nat × Nat)
    (l : List Block) (st : Nat × Nat)
    (found : LabelsFound whole.find whole.get)
    (hfind : ∀ b ∈ l, (findBlockL f.blocks.toList b.id == some b) = true)
    (h : walk2 prog whole code f ob total inCert outCert ls bEquiv noDup offset after last l st = true)
    (pre : Array Insn) (hpre : pre.size = st.1) :
    walk prog whole code f ob total inCert outCert ls bEquiv noDup offset after l (pre, st.2) = true ∧
      ∃ code' : Array Insn, code'.size = last.1 ∧
        walkTo f ls (findIn ob.toList) after l (pre, st.2) = (code', last.2) := by
  induction l generalizing st pre with
  | nil =>
    simp only [walk2, Bool.and_eq_true] at h
    refine ⟨rfl, pre, hpre.trans (Nat.eq_of_beq_eq_true h.1), ?_⟩
    rw [walkTo, Nat.eq_of_beq_eq_true h.2]
  | cons b rest ih =>
    simp only [walk2, Bool.and_eq_true, findInL_eq] at h
    have hhead := headL_append f ls b pre st.2
    have hterm := termL_append f ls (findIn ob.toList) b.term ((rest.head?.map (·.id)).or after) pre
      (headL f ls b (#[], st.2)).1 (headL f ls b (#[], st.2)).2
    have hrest := ih _ (fun x hx => hfind x (List.mem_cons_of_mem _ hx)) h.2 (pre ++ (termL f ls (findIn ob.toList) b.term
      ((rest.head?.map (·.id)).or after) (headL f ls b (#[], st.2))).1)
      (by rw [Array.size_append, hpre]; rfl)
    refine ⟨?_, ?_⟩
    · simp only [walk, Bool.and_eq_true]
      rw [hhead]
      refine ⟨?_, ?_⟩
      · rw [Array.size_append, hpre]
        exact blockOk_of_blockOkAt found (hfind b (List.mem_cons_self ..)) h.1
      · rw [hterm]
        exact hrest.1
    · rw [walkTo, hhead, hterm]
      exact hrest.2

/-- `pieceOk` with the lengths of the code in place of the code. -/
def pieceOk2 (s : FuncCertSpec) (prog : Program) (whole : Array Insn)
    (offset size first count : Nat) (st st' : Nat × Nat) : Bool :=
  let blocks := (s.orderedBlocks.toList.drop first).take count
  let after := (s.orderedBlocks.toList.drop (first + count)).head?.map (·.id)
  walk2 prog (.fast whole) (.fast (codeAt whole offset size)) s.func s.orderedBlocks
    s.totalStackBytes s.inCert s.outCert s.locTable true true offset after st' blocks st

theorem pieceOk_of_pieceOk2 {s : FuncCertSpec} {prog : Program} {whole : Array Insn}
    {offset size first count : Nat} {st st' : Nat × Nat}
    (found : LabelsFound (findLabelIdx whole) (fun i => whole[i]?))
    (hfind : ∀ b ∈ s.orderedBlocks.toList, (findBlockL s.func.blocks.toList b.id == some b) = true)
    (h : pieceOk2 s prog whole offset size first count st st' = true)
    (pre : Array Insn) (hpre : pre.size = st.1) :
    ∃ code' : Array Insn, code'.size = st'.1 ∧
      pieceOk s prog whole offset size first count (pre, st.2) (code', st'.2) = true := by
  obtain ⟨hwalk, code', hsize, hto⟩ := walk_of_walk2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (by rw [View.fast_eq]; exact found)
    (fun b hb => hfind b (List.mem_of_mem_drop (List.mem_of_mem_take hb))) h pre hpre
  refine ⟨code', hsize, ?_⟩
  unfold pieceOk
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hwalk, hto⟩

theorem blocksFrom_piece2 {s : FuncCertSpec} {prog : Program} {whole : Array Insn}
    {offset size first count : Nat} {st st' : Nat × Nat}
    (found : LabelsFound (findLabelIdx whole) (fun i => whole[i]?))
    (hfind : ∀ b ∈ s.orderedBlocks.toList, (findBlockL s.func.blocks.toList b.id == some b) = true)
    (h : pieceOk2 s prog whole offset size first count st st' = true)
    (hrest : ∀ code : Array Insn, code.size = st'.1 →
      blocksFrom s prog whole offset size (first + count) (code, st'.2) = true)
    (pre : Array Insn) (hpre : pre.size = st.1) :
    blocksFrom s prog whole offset size first (pre, st.2) = true := by
  obtain ⟨code', hsize, hpiece⟩ := pieceOk_of_pieceOk2 found hfind h pre hpre
  exact blocksFrom_piece hpiece (hrest code' hsize)

/-! ### The whole program written out as a tree

A certificate has the code of the program as a tree and its labels as a table, each proved once. A piece reads
its function's code from them too: the kernel then builds neither for each piece. -/

/-- The program, from its tree and its label table. -/
def View.ofTree (whole : Array Insn) (tree : CodeTree.Tree Insn) (table : ElfReplay.LabelTree) : View :=
  ⟨fun i => tree.get i, table.lookup, whole.size⟩

/-- The `size` instructions from `offset` on, from the tree and the label table of the whole program. -/
def View.part (tree : CodeTree.Tree Insn) (table : ElfReplay.LabelTree) (offset size : Nat) : View :=
  ⟨fun i => bif Nat.blt i size then tree.get (offset + i) else none,
   fun name =>
    match table.lookup name with
    | some pc => bif Nat.ble offset pc && Nat.blt pc (offset + size) then some (pc - offset) else none
    | none => none,
   size⟩

/-- What a certificate proves of the tree and the table. -/
structure Written (whole : Array Insn) (tree : CodeTree.Tree Insn) (table : ElfReplay.LabelTree) : Prop where
  sized : tree.sized = true
  code : tree.flat [] = whole.toList
  labels : ElfReplay.LabelTree.ofLabels (CodeTree.labelsFrom 0 whole.toList) = table

theorem Written.get {whole : Array Insn} {tree : CodeTree.Tree Insn} {table : ElfReplay.LabelTree}
    (w : Written whole tree table) (i : Nat) : tree.get i = whole[i]? := by
  rw [tree.get_flat w.sized, w.code, Array.getElem?_toList]

theorem Written.lookup {whole : Array Insn} {tree : CodeTree.Tree Insn} {table : ElfReplay.LabelTree}
    (w : Written whole tree table) (name : String) : table.lookup name = findLabelIdx whole name := by
  rw [← w.labels]
  exact (ElfReplay.LabelTree.lookup_ofLabels _ name).trans (CodeTree.findIn_labelsOf whole name)

theorem View.ofTree_eq {whole : Array Insn} {tree : CodeTree.Tree Insn} {table : ElfReplay.LabelTree}
    (w : Written whole tree table) : View.ofTree whole tree table = View.fast whole := by
  rw [View.fast_eq]
  simp only [View.ofTree, View.ofArray, funext w.get, funext w.lookup]

private theorem findLabelList_of_mem {name : String} {code : List Insn} (h : Insn.label name ∈ code) :
    findLabelList name code ≠ none := by
  induction code with
  | nil => exact (nomatch h)
  | cons insn rest ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [findLabelList]
    · have := ih h
      cases insn
      case label other =>
        simp only [findLabelList]
        split
        · exact Option.some_ne_none _
        · simpa using this
      all_goals simpa [findLabelList] using this

private theorem codeAt_get (whole : Array Insn) (offset size i : Nat) :
    (codeAt whole offset size)[i]? = if i < size then whole[offset + i]? else none := by
  unfold codeAt
  rw [List.getElem?_toArray, List.getElem?_take, List.getElem?_drop, Array.getElem?_toList]

theorem View.part_eq {whole : Array Insn} {tree : CodeTree.Tree Insn} {table : ElfReplay.LabelTree}
    (w : Written whole tree table) (found : LabelsFound (findLabelIdx whole) (fun i => whole[i]?))
    {offset size : Nat} (hs : (codeAt whole offset size).size = size) :
    View.part tree table offset size = View.fast (codeAt whole offset size) := by
  have hget : (fun i => bif Nat.blt i size then tree.get (offset + i) else none)
      = fun i => (codeAt whole offset size)[i]? := by
    funext i
    rw [codeAt_get, w.get]
    by_cases hi : i < size
    · rw [ite_eq_left hi, (Nat.blt_eq).mpr hi, Bool.cond_true]
    · rw [ite_eq_right hi, Bool.eq_false_iff.mpr (fun h => hi ((Nat.blt_eq).mp h)), Bool.cond_false]
  have hfind : (fun name => match table.lookup name with
      | some pc => bif Nat.ble offset pc && Nat.blt pc (offset + size) then some (pc - offset) else none
      | none => none) = findLabelIdx (codeAt whole offset size) := by
    funext name
    rw [w.lookup]
    cases hc : findLabelIdx (codeAt whole offset size) name with
    | some i =>
      have hat := findLabelList_fetch _ _ _ hc
      rw [Array.getElem?_toList, codeAt_get] at hat
      by_cases hi : i < size
      · rw [ite_eq_left hi] at hat
        rw [found _ _ hat]
        have h1 : Nat.ble offset (offset + i) = true := Nat.ble_eq.mpr (Nat.le_add_right ..)
        have h2 : Nat.blt (offset + i) (offset + size) = true := (Nat.blt_eq).mpr (by omega)
        simp only [h1, h2, Bool.and_self, Bool.cond_true, Nat.add_sub_cancel_left]
      · rw [ite_eq_right hi] at hat
        exact (nomatch hat)
    | none =>
      cases hw : findLabelIdx whole name with
      | none => rfl
      | some pc =>
        have hat := findLabelList_fetch _ _ _ hw
        rw [Array.getElem?_toList] at hat
        cases hin : Nat.ble offset pc && Nat.blt pc (offset + size) with
        | false => simp only [hin, Bool.cond_false]
        | true =>
          have hin := Bool.and_eq_true_iff.mp hin
          have h1 := Nat.ble_eq.mp hin.1
          have h2 := (Nat.blt_eq).mp hin.2
          have hcode : (codeAt whole offset size).toList[pc - offset]? = some (.label name) := by
            rw [Array.getElem?_toList, codeAt_get, ite_eq_left (by omega), Nat.add_sub_cancel' h1]
            exact hat
          exact absurd hc (findLabelList_of_mem (List.mem_of_getElem? hcode))
  rw [View.fast_eq]
  simp only [View.part, View.ofArray, hs]
  rw [hget, hfind]

/-- `pieceOk2` with the program's code and labels written out. -/
def pieceOk3 (s : FuncCertSpec) (prog : Program) (whole : Array Insn) (tree : CodeTree.Tree Insn)
    (table : ElfReplay.LabelTree) (offset size first count : Nat) (st st' : Nat × Nat) : Bool :=
  let blocks := (s.orderedBlocks.toList.drop first).take count
  let after := (s.orderedBlocks.toList.drop (first + count)).head?.map (·.id)
  walk2 prog (.ofTree whole tree table) (.part tree table offset size) s.func s.orderedBlocks
    s.totalStackBytes s.inCert s.outCert s.locTable true true offset after st' blocks st

theorem blocksFrom_piece3 {s : FuncCertSpec} {prog : Program} {whole : Array Insn}
    {tree : CodeTree.Tree Insn} {table : ElfReplay.LabelTree}
    {offset size first count : Nat} {st st' : Nat × Nat}
    (w : Written whole tree table)
    (found : LabelsFound (findLabelIdx whole) (fun i => whole[i]?))
    (hs : (codeAt whole offset size).size = size)
    (back : BlocksIn s.orderedBlocks.toList s.func.blocks.toList)
    (h : pieceOk3 s prog whole tree table offset size first count st st' = true)
    (hrest : ∀ code : Array Insn, code.size = st'.1 →
      blocksFrom s prog whole offset size (first + count) (code, st'.2) = true)
    (pre : Array Insn) (hpre : pre.size = st.1) :
    blocksFrom s prog whole offset size first (pre, st.2) = true := by
  unfold pieceOk3 at h
  rw [View.ofTree_eq w, View.part_eq w found hs] at h
  exact blocksFrom_piece2 found back.find h hrest pre hpre

theorem blocksFrom_end (s : FuncCertSpec) (prog : Program) (whole : Array Insn)
    (offset size first : Nat) (st : St) (h : s.orderedBlocks.size ≤ first) :
    blocksFrom s prog whole offset size first st = true := by
  unfold blocksFrom
  rw [List.drop_of_length_le (Array.length_toList ▸ h)]
  rfl

theorem checkFast_of_pieces (s : FuncCertSpec) (prog : Program) (whole : Array Insn)
    (func : Func) (offset size : Nat)
    (hcode : checkFrameCode s whole offset size = true)
    (hfunc : s.func = func)
    (there : BlocksIn s.func.blocks.toList s.orderedBlocks.toList)
    (back : BlocksIn s.orderedBlocks.toList s.func.blocks.toList)
    (hhead : checkFrameHead s = true)
    (hrefine : BlocksRefine s prog 0)
    (hplace : checkFramePlaced whole offset size = true)
    (hshape : checkFrameShape s whole offset size = true)
    (hblocks : blocksFrom s prog whole offset size 0 (#[], 0) = true) :
    s.checkFast prog whole func offset = true := by
  subst hfunc
  apply checkFast_of_walk
  unfold blocksFrom at hblocks
  unfold checkFramePlaced at hplace
  unfold checkFrameShape at hshape
  unfold checkFrameHead at hhead
  simp only [Bool.and_eq_true] at hplace hshape hhead
  obtain ⟨hplaced, hlabels⟩ := hplace
  obtain ⟨⟨⟨hlength, hpro⟩, hparams⟩, hnodup⟩ := hshape
  obtain ⟨⟨⟨hsize, halloc⟩, hzero⟩, hfirst⟩ := hhead
  have hcode' := code_of_checkFrameCode hcode
  have hequiv := there.equiv back (Nat.eq_of_beq_eq_true hlength)
  have hsame := there.refl_of.equiv there.refl_of rfl
  have hall := there.any
  rw [listNoDupBits_eq] at hnodup
  have hboth : ∀ b ∈ s.orderedBlocks.toList, refineOk s prog b = true := List.all_eq_true.mp hrefine
  have hvalid : validateFuncRefinementFullL prog.helpers.toList s.func s.orderedBlocks s.totalStackBytes
      s.locTable s.inCert s.outCert = true := by
    unfold validateFuncRefinementFullL checkAllocCertL
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨hsize, halloc, List.all_eq_true.mpr fun b hb => (Bool.and_eq_true_iff.mp (hboth b hb)).1⟩, hzero⟩,
      hequiv⟩, hfirst⟩, List.all_eq_true.mpr fun b hb => (Bool.and_eq_true_iff.mp (hboth b hb)).2⟩
  unfold checkFunctionWalk
  simp only [hcode', hequiv, hnodup, decide_true, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals first
    | trivial
    | assumption

end LeanSVM.Compiler.MachineReplayWalk

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.MachineReplayWalk."

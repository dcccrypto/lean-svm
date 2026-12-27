/-
  LeanSVM.Compiler.LabelTree (`lean-svm#173`): the targets of jumps and calls, looked up in a search tree.

  `findLabelPc` walks the label table and compares strings, which for a large program costs the kernel more than
  the rest of encoding. Here the labels go into a tree once, by the number of their name, and a certificate
  looks each target up there. `lookup_ofLabels` says that the tree answers as the table does.
-/
import LeanSVM.Compiler.ElfReplayCore
import LeanSVM.SBPF.UniqueLabels

set_option autoImplicit false

namespace LeanSVM.Compiler.ElfReplay

open LeanSVM LeanSVM.SBPF
open LeanSVM.SBPF.AssembleBridge (nameCode nameCode_injective)

/-- A search tree on `h`, with a label's name as the number `key` and its place `pc`. -/
inductive LabelTree where
  | leaf
  | node (h key pc : Nat) (l r : LabelTree)

namespace LabelTree

/-- Spreads the numbers of names, so that a tree built in program order stays shallow. Nothing is proved of it. -/
def mix (k : Nat) : Nat := k % 2305843009213693951 * 0x9E3779B97F4A7C15 % 0x10000000000000000

def get (h k : Nat) : LabelTree → Option Nat
  | .leaf => none
  | .node h' k' pc l r => if k = k' then some pc else if h < h' then get h k l else get h k r

/-- A new name is added; a name that is there keeps its place. -/
def insert (h k pc : Nat) : LabelTree → LabelTree
  | .leaf => .node h k pc .leaf .leaf
  | .node h' k' pc' l r =>
    if k = k' then .node h' k' pc' l r
    else if h < h' then .node h' k' pc' (insert h k pc l) r
    else .node h' k' pc' l (insert h k pc r)

/-- `insert`, then `next`. The new tree is a constructor when `next` gets it, so the kernel piles up no
    unevaluated insertions. -/
def insertThen {α : Type} (h k pc : Nat) : LabelTree → (LabelTree → α) → α
  | .leaf, next => next (.node h k pc .leaf .leaf)
  | .node h' k' pc' l r, next =>
    if k = k' then next (.node h' k' pc' l r)
    else if h < h' then insertThen h k pc l (fun l' => next (.node h' k' pc' l' r))
    else insertThen h k pc r (fun r' => next (.node h' k' pc' l r'))

/-- The entries are `(mix key, key, pc)`. -/
def build : List (Nat × Nat × Nat) → LabelTree → LabelTree
  | [], t => t
  | e :: es, t => insertThen e.1 e.2.1 e.2.2 t (build es)

/-- The entry of a label. -/
def entry (p : String × Nat) : Nat × Nat × Nat := (mix (nameCode p.1), nameCode p.1, p.2)

/-- The tree of a label table. -/
def ofLabels (table : List (String × Nat)) : LabelTree := build (table.map entry) .leaf

/-- The place of a label. -/
def lookup (t : LabelTree) (name : String) : Option Nat := t.get (mix (nameCode name)) (nameCode name)

/-- `findLabelPc`, from the tree. -/
def find (t : LabelTree) (name : String) : Except String Nat :=
  match t.lookup name with
  | some pc => .ok pc
  | none => .error s!"undefined sBPF label: {name}"

private theorem insertThen_eq {α : Type} (h k pc : Nat) (t : LabelTree) (next : LabelTree → α) :
    insertThen h k pc t next = next (insert h k pc t) := by
  induction t generalizing next with
  | leaf => rfl
  | node h' k' pc' l r ihl ihr =>
    simp only [insertThen, insert]
    split
    · rfl
    · split
      · rw [ihl]
      · rw [ihr]

private theorem get_insert (h k h' k' pc' : Nat) (same : k = k' → h = h') (t : LabelTree) :
    get h k (insert h' k' pc' t) = (get h k t).or (if k = k' then some pc' else none) := by
  induction t with
  | leaf =>
    simp only [insert, get, ite_self, Option.none_or]
  | node h0 k0 p0 l r ihl ihr =>
    simp only [insert]
    by_cases added : k' = k0
    · rw [ite_eq_left added]
      by_cases hk : k = k'
      · have hk0 : k = k0 := hk.trans added
        simp only [get, ite_eq_left hk0, Option.some_or]
      · simp only [ite_eq_right hk, Option.or_none]
    · rw [ite_eq_right added]
      by_cases hk0 : k = k0
      · split <;> simp only [get, ite_eq_left hk0, Option.some_or]
      · by_cases down : h' < h0
        · rw [ite_eq_left down]
          simp only [get, ite_eq_right hk0]
          split
          · exact ihl
          · rename_i up
            have hk : k ≠ k' := fun e => up (same e ▸ down)
            simp only [ite_eq_right hk, Option.or_none]
        · rw [ite_eq_right down]
          simp only [get, ite_eq_right hk0]
          split
          · rename_i up
            have hk : k ≠ k' := fun e => down (same e ▸ up)
            simp only [ite_eq_right hk, Option.or_none]
          · exact ihr

private theorem get_build (k : Nat) :
    ∀ (es : List (Nat × Nat × Nat)) (t : LabelTree), (∀ e ∈ es, e.1 = mix e.2.1) →
      get (mix k) k (build es t) = (get (mix k) k t).or ((es.find? fun e => k = e.2.1).map (·.2.2))
  | [], t, _ => by simp only [build, List.find?_nil, Option.map_none, Option.or_none]
  | e :: es, t, mixed => by
    have he := mixed e (List.mem_cons_self ..)
    simp only [build, insertThen_eq]
    rw [get_build k es _ (fun x hx => mixed x (List.mem_cons_of_mem _ hx)),
      get_insert _ _ _ _ _ (fun hk => by rw [hk, he]), Option.or_assoc]
    congr 1
    by_cases hk : k = e.2.1
    · simp [hk]
    · simp [hk]

/-- The tree of a table answers as the table does. A name may occur twice: a search of the table takes the first
    entry, and so does the tree, since `insert` leaves a name that is there. -/
theorem lookup_ofLabels (table : List (String × Nat)) (name : String) :
    (ofLabels table).lookup name = (table.find? fun p => p.1 == name).map (·.2) := by
  have mixed : ∀ e ∈ table.map entry, e.1 = mix e.2.1 := by
    intro e he
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
    rfl
  have same : ((fun e : Nat × Nat × Nat => decide (nameCode name = e.2.1)) ∘ entry)
      = fun p : String × Nat => p.1 == name := by
    funext p
    simp only [Function.comp_apply, entry]
    have both : nameCode name = nameCode p.1 ↔ p.1 = name :=
      ⟨fun e => (nameCode_injective e).symm, fun e => by rw [e]⟩
    exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (both.trans beq_iff_eq.symm))
  rw [lookup, ofLabels, get_build _ _ _ mixed, get, Option.none_or, List.find?_map, Option.map_map, same]
  rfl

theorem findLabelPc_of_tree (table : List (String × Nat)) (t : LabelTree) (built : ofLabels table = t) :
    ∀ name pc, find t name = .ok pc → findLabelPc table name = .ok pc := by
  intro name pc h
  subst built
  simp only [find, lookup_ofLabels] at h
  unfold findLabelPc
  revert h
  cases table.find? fun p => p.1 == name with
  | none => intro h; cases h
  | some p => exact id

/-- No number of the list is in the tree or occurs twice in the list. -/
def allNew : List Nat → LabelTree → Bool
  | [], _ => true
  | k :: ks, t =>
    match t.get (mix k) k with
    | some _ => false
    | none => insertThen (mix k) k 0 t (allNew ks)

private theorem nodup_of_allNew : ∀ (ks : List Nat) (t : LabelTree), allNew ks t = true →
    ks.Nodup ∧ ∀ k ∈ ks, t.get (mix k) k = none
  | [], _, _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | k :: ks, t, h => by
    simp only [allNew] at h
    split at h
    · cases h
    · rename_i missing
      rw [insertThen_eq] at h
      obtain ⟨distinct, new⟩ := nodup_of_allNew ks _ h
      have apart : ∀ other ∈ ks, ¬ other = k ∧ t.get (mix other) other = none := by
        intro other hmem
        have hnew := new other hmem
        rw [get_insert _ _ _ _ _ (fun e => by rw [e]), Option.or_eq_none_iff] at hnew
        refine ⟨fun e => ?_, hnew.1⟩
        rw [if_pos e] at hnew
        cases hnew.2
      refine ⟨List.nodup_cons.mpr ⟨fun hmem => (apart k hmem).1 rfl, distinct⟩, fun other hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact missing
      · exact (apart other hmem).2

theorem uniqueLabels_of_allNew (names : List String) (h : allNew (names.map nameCode) .leaf = true) :
    AssembleBridge.uniqueLabels names = true := by
  apply AssembleBridge.uniqueLabels_of_nodup
  exact (nodup_of_allNew _ _ h).1.of_map _ fun a b hab he => hab (by rw [he])

end LabelTree

private theorem encodeInsnAt_mono (look : String → Except String Nat) (lp : List (String × Nat))
    (agrees : ∀ name pc, look name = .ok pc → findLabelPc lp name = .ok pc) (roBase : UInt64) (roSize curPc : Nat)
    (i : Insn) (b : ByteArray) (h : encodeInsnAt look roBase roSize curPc i = .ok b) :
    encodeInsn lp roBase roSize curPc i = .ok b := by
  have step : ∀ (tgt : String) (f : Nat → Except String ByteArray),
      (look tgt >>= f) = .ok b → (findLabelPc lp tgt >>= f) = .ok b := by
    intro tgt f hf
    cases found : look tgt with
    | error e => rw [found] at hf; cases hf
    | ok pc => rw [found] at hf; rw [agrees _ _ found]; exact hf
  unfold encodeInsn
  cases i with
  | ja tgt => exact step _ _ h
  | jccReg c d s tgt => exact step _ _ h
  | jccImm c d i tgt => exact step _ _ h
  | callLocal tgt => exact step _ _ h
  | _ => exact h

/-- What is encoded with a lookup that agrees with the table is the encoding with the table. -/
theorem encodeList_of_encodeListAt (look : String → Except String Nat) (lp : List (String × Nat))
    (agrees : ∀ name pc, look name = .ok pc → findLabelPc lp name = .ok pc) (roBase : UInt64) (roSize : Nat) :
    ∀ (insns : List Insn) (startPc : Nat) (r : List UInt8 × Nat),
      encodeListAt look roBase roSize startPc insns = .ok r → encodeList lp roBase roSize startPc insns = .ok r
  | [], _, _, h => h
  | insn :: rest, startPc, r, h => by
    simp only [encodeListAt] at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
      · rename_i bs endPc hrest
        simp only [encodeList_cons]
        rw [encodeInsnAt_mono look lp agrees _ _ _ _ _ hb,
          encodeList_of_encodeListAt look lp agrees roBase roSize rest _ _ hrest]
        exact h

/-- `callOffsetsFitInt32` with the lookup of a call's target as an argument. -/
def callOffsetsFitAt (look : String → Except String Nat) : List Insn → Nat → Bool
  | [], _ => true
  | insn :: rest, pc =>
    (match insn with
      | .callLocal tgt =>
        match look tgt with
        | .error _ => false
        | .ok tPc =>
          let d : Int := (tPc : Int) - ((pc + 1 : Nat) : Int)
          decide (-2147483648 ≤ d) && decide (d ≤ 2147483647)
      | _ => true) && callOffsetsFitAt look rest (pc + insn.slotCount)

/-- What fits with a lookup that agrees with the table fits with the table. -/
theorem callOffsetsFit_of_callOffsetsFitAt (look : String → Except String Nat) (lp : List (String × Nat))
    (agrees : ∀ name pc, look name = .ok pc → findLabelPc lp name = .ok pc) :
    ∀ (insns : List Insn) (pc : Nat), callOffsetsFitAt look insns pc = true →
      AssembleBridge.callOffsetsFitInt32 lp insns pc = true
  | [], _, _ => rfl
  | insn :: rest, pc, h => by
    simp only [callOffsetsFitAt, Bool.and_eq_true] at h
    simp only [AssembleBridge.callOffsetsFitInt32, Bool.and_eq_true]
    refine ⟨?_, callOffsetsFit_of_callOffsetsFitAt look lp agrees rest _ h.2⟩
    have hInsn := h.1
    cases insn with
    | callLocal tgt =>
      simp only at hInsn
      split at hInsn
      · cases hInsn
      · rename_i tPc hLook
        have hTable := agrees _ _ hLook
        unfold findLabelPc at hTable
        split at hTable
        · rename_i nm t hFind
          cases hTable
          simp only [AssembleBridge.callOffsetOk, hFind, Option.elim_some]
          exact hInsn
        · cases hTable
    | _ => rfl

/-- The same for the labels of the instructions themselves, as `checkAsmBridge` asks for it. -/
theorem callOffsetsFit_of_collected (look : String → Except String Nat) (insns : List Insn)
    (lp : List (String × Nat)) (endPc : Nat) (collected : collectLabelsFrom insns [] 0 = (lp, endPc))
    (agrees : ∀ name pc, look name = .ok pc → findLabelPc lp name = .ok pc)
    (fits : callOffsetsFitAt look insns 0 = true) :
    AssembleBridge.callOffsetsFitInt32 (AssembleBridge.collectLabelsFrom insns [] 0).1 insns 0 = true := by
  have same : AssembleBridge.collectLabelsFrom insns [] 0 = collectLabelsFrom insns [] 0 := rfl
  rw [same, collected]
  exact callOffsetsFit_of_callOffsetsFitAt look lp agrees insns 0 fits

end LeanSVM.Compiler.ElfReplay

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ElfReplay.LabelTree."
#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Compiler.ElfReplay.callOffsetsFit_of_collected"

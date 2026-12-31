import LeanSVM.Verify.CpiSafePda

/-!
# A frame of the stack and one call, under the guard (`lean-svm#173`)

The SDK functions that call write their tables into a new frame. `frame_same` is that shape once: the frame, the
stores of the instruction data, the tables and the call. `CpiSafeCreate` and `CpiSafeSpl` use it.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace LeanSVM.Verify.CpiSafeFrame

open LeanSVM.Verify.CpiSafeSeeds

open LeanSVM LeanSVM.Verify LeanSVM.Verify.DslPdaExt LeanSVM.Verify.DslCreateRecord
open LeanSVM.Compiler LeanSVM.Compiler.CpiClear LeanSVM.Compiler.CpiContract LeanSVM.Compiler.CpiSafe
open LeanSVM.Compiler.LowerStackCell LeanSVM.Compiler.LowerObservation LeanSVM.Compiler.CompileProofs
open LeanSVM.Verify.CpiInvokeClear LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiSafeBound LeanSVM.Verify.CpiSafeRaw
open LeanSVM.Verify.CpiSafeParse LeanSVM.Verify.CpiSafeEntry LeanSVM.Verify.Query LeanSVM.Verify.Handler
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiSafePda

variable [GuardCode] {C : Clear}

/-! ## What the stores of a helper leave -/

/-- Only stack memory changed: the account input, the record and the stack pointer are as before. -/
structure Stays (s t : SvmState) : Prop where
  stack : t.stackSp = s.stackSp
  slots : t.callerSlots = s.callerSlots
  input : ∀ a : Ptr, ACC_MEM_LO.toNat ≤ a.toNat → t.mem a = s.mem a

theorem Stays.refl (s : SvmState) : Stays s s := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Stays.trans {s t u : SvmState} (a : Stays s t) (b : Stays t u) : Stays s u :=
  ⟨b.stack.trans a.stack, b.slots.trans a.slots, fun x h => (b.input x h).trans (a.input x h)⟩

/-- A step that only writes below the account input. -/
def Scratch {α : Type} (act : SolanaM α) : Prop := ∀ s a t, act s = .ok a t → Stays s t

theorem Scratch.bind {α β : Type} {act : SolanaM α} {next : α → SolanaM β} (first : Scratch act)
    (rest : ∀ a, Scratch (next a)) : Scratch (act >>= next) := fun s b t run => by
  obtain ⟨a, u, one, two⟩ := (bind_ok_iff ..).mp run
  exact (first _ _ _ one).trans (rest a _ _ _ two)

theorem scratch_store64 {p off v : UInt64} (low : (p + off).toNat + 8 ≤ ACC_MEM_LO.toNat) :
    Scratch (storeU64 p off v) := fun s _ _ run => by
  cases run
  have top : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  exact ⟨rfl, rfl, fun x high => LeanSVM.Verify.MemBytes.writeU64_mem_outside _ _ _ _ (by omega)
    (Or.inr (by omega))⟩

theorem scratch_store32 {p off : UInt64} {v : UInt32} (low : (p + off).toNat + 4 ≤ ACC_MEM_LO.toNat) :
    Scratch (storeU32 p off v) := fun s _ _ run => by
  cases run
  have top : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  have four : (4 : UInt64).toNat = 4 := rfl
  exact ⟨rfl, rfl, fun x high => mem_writeU32_outside s (p + off) x v (by omega) fun h => by
    have := h.2
    omega⟩

theorem scratch_rawStore64 {p v : UInt64} (low : p.toNat + 8 ≤ ACC_MEM_LO.toNat) :
    Scratch (rawStoreU64 p v) := fun s _ _ run => by
  cases run
  have top : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  exact ⟨rfl, rfl, fun x high => LeanSVM.Verify.MemBytes.writeU64_mem_outside _ _ _ _ (by omega)
    (Or.inr (by omega))⟩

theorem scratch_store8 {p off : UInt64} {v : UInt8} (low : (p + off).toNat + 1 ≤ ACC_MEM_LO.toNat) :
    Scratch (storeU8 p off v) := fun s _ _ run => by
  cases run
  refine ⟨rfl, rfl, fun x high => ?_⟩
  unfold SvmState.writeU8
  dsimp only
  split
  · next same =>
    have same' : x = p + off := by simpa using same
    subst same'
    omega
  · rfl

theorem scratch_load (p : UInt64) : Scratch (rawLoadU64 p) := fun s _ _ run => by
  cases run
  exact .refl s

theorem scratch_copy {dst src : Ptr} (low : dst.toNat + 32 ≤ ACC_MEM_LO.toNat) :
    Scratch (pubkeyCopy dst src) := by
  have top : ACC_MEM_LO.toNat < 2 ^ 63 := by decide
  have at_ : ∀ k : UInt64, k.toNat ≤ 24 → (dst + k).toNat = dst.toNat + k.toNat := fun k h =>
    add_toNat (by omega)
  have a8 := at_ 8 (by decide)
  have a16 := at_ 16 (by decide)
  have a24 := at_ 24 (by decide)
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  unfold pubkeyCopy
  exact (scratch_load _).bind fun _ => (scratch_rawStore64 (by omega)).bind fun _ =>
    (scratch_load _).bind fun _ => (scratch_rawStore64 (by omega)).bind fun _ =>
    (scratch_load _).bind fun _ => (scratch_rawStore64 (by omega)).bind fun _ =>
    (scratch_load _).bind fun _ => scratch_rawStore64 (by omega)

theorem copy_quiet (dst src : Ptr) : CpiSafeBound.Quiet (pubkeyCopy dst src) := by
  have store : ∀ p v, CpiSafeBound.Quiet (rawStoreU64 p v) := fun p v => by
    have same : rawStoreU64 p v = storeU64 p 0 v := by
      unfold storeU64
      rw [UInt64.add_zero]
    rw [same]
    exact storeU64_quiet _ _ _
  unfold pubkeyCopy
  exact (loadU64_quiet _).bind fun _ => (store _ _).bind fun _ => (loadU64_quiet _).bind fun _ =>
    (store _ _).bind fun _ => (loadU64_quiet _).bind fun _ => (store _ _).bind fun _ =>
    (loadU64_quiet _).bind fun _ => store _ _

/-! ## One call of the System program -/

/-- How much lower the stack may be after a step, and no higher. -/
def Lowered (n : Nat) (s t : SvmState) : Prop :=
  s.stackSp.toNat ≤ t.stackSp.toNat + n ∧ t.stackSp.toNat ≤ s.stackSp.toNat ∧
    ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → x.toNat < ACC_MEM_LO.toNat → t.mem x = s.mem x

theorem Lowered.trans {n m : Nat} {s t u : SvmState} (a : Lowered n s t) (b : Lowered m t u) :
    Lowered (n + m) s u :=
  ⟨by have := a.1; have := b.1; omega, Nat.le_trans b.2.1 a.2.1,
    fun x h h' => (b.2.2 x (Nat.le_trans a.2.1 h) h').trans (a.2.2 x h h')⟩

theorem Lowered.mono {n m : Nat} {s t : SvmState} (a : Lowered n s t) (le : n ≤ m) : Lowered m s t :=
  ⟨Nat.le_trans a.1 (Nat.add_le_add_left le _), a.2⟩

/-- The seeds are still there after steps that leave the stack above. -/
theorem seeds_after {n : Nat} {s t : SvmState} {p len : UInt64} (seeds : SeedsKept s.stackSp s.mem p len)
    (low : Lowered n s t) : SeedsKept t.stackSp t.mem p len :=
  seeds.lower low.2.1 low.2.2

/-- A step that writes nothing from `top` up. -/
def Keeps {α : Type} (top : Ptr) (act : SolanaM α) : Prop :=
  ∀ s a t, act s = .ok a t → ∀ x : Ptr, top.toNat ≤ x.toNat → t.mem x = s.mem x

theorem Keeps.bind {α β : Type} {top : Ptr} {act : SolanaM α} {next : α → SolanaM β} (first : Keeps top act)
    (rest : ∀ a, Keeps top (next a)) : Keeps top (act >>= next) := fun s b t run x h => by
  obtain ⟨a, u, one, two⟩ := (bind_ok_iff ..).mp run
  exact (rest a _ _ _ two x h).trans (first _ _ _ one x h)

theorem keeps_load (p : Ptr) (top : Ptr) : Keeps top (rawLoadU64 p) := fun s _ _ run x _ => by
  cases run
  rfl

theorem keeps_rawStore64 {p v top : Ptr} (fits : p.toNat + 8 ≤ 2 ^ 64) (le : p.toNat + 8 ≤ top.toNat) :
    Keeps top (rawStoreU64 p v) := fun s _ _ run x high => by
  cases run
  exact LeanSVM.Verify.MemBytes.writeU64_mem_outside _ _ _ _ fits (Or.inr (by omega))

theorem keeps_store64 {p off v top : Ptr} (fits : (p + off).toNat + 8 ≤ 2 ^ 64)
    (le : (p + off).toNat + 8 ≤ top.toNat) : Keeps top (storeU64 p off v) := keeps_rawStore64 fits le

theorem keeps_store32 {p off top : Ptr} {v : UInt32} (fits : (p + off).toNat + 4 ≤ 2 ^ 64)
    (le : (p + off).toNat + 4 ≤ top.toNat) : Keeps top (storeU32 p off v) := fun s _ _ run x high => by
  cases run
  exact mem_writeU32_outside s (p + off) x v fits fun h => by
    have := h.2
    have four : (4 : UInt64).toNat = 4 := rfl
    omega

theorem keeps_store8 {p off top : Ptr} {v : UInt8} (le : (p + off).toNat + 1 ≤ top.toNat) :
    Keeps top (storeU8 p off v) := fun s _ _ run x high => by
  cases run
  change (if x == p + off then v else s.mem x) = s.mem x
  have ne : x ≠ p + off := fun h => by
    rw [h] at high
    omega
  rw [beq_false_of_ne ne]
  rfl

theorem keeps_copy {dst src top : Ptr} (le : dst.toNat + 32 ≤ top.toNat) : Keeps top (pubkeyCopy dst src) := by
  have cell := top.toNat_lt
  have at_ : ∀ k : UInt64, k.toNat ≤ 24 → (dst + k).toNat = dst.toNat + k.toNat := fun k h =>
    add_toNat (by omega)
  have a8 := at_ 8 (by decide)
  have a16 := at_ 16 (by decide)
  have a24 := at_ 24 (by decide)
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n16 : (16 : UInt64).toNat = 16 := rfl
  have n24 : (24 : UInt64).toNat = 24 := rfl
  unfold pubkeyCopy
  exact (keeps_load _ _).bind fun _ => (keeps_rawStore64 (by omega) (by omega)).bind fun _ =>
    (keeps_load _ _).bind fun _ => (keeps_rawStore64 (by omega) (by omega)).bind fun _ =>
    (keeps_load _ _).bind fun _ => (keeps_rawStore64 (by omega) (by omega)).bind fun _ =>
    (keeps_load _ _).bind fun _ => keeps_rawStore64 (by omega) (by omega)

/-- A frame of `n` bytes, the stores of the instruction data, the tables and one call. -/
theorem frame_same (covers : ∀ m inv, Seen cpiPriv m inv → C m inv) {accs : List AccountView}
    {s : SvmState} (holds : Holds accs s) (n : UInt64) (aligned : ((n + 7) &&& 0xfffffffffffffff8) = n)
    (room : AllocBound.frameTop callDepthCpi + n.toNat ≤ s.stackSp.toNat) {stores : Ptr → SolanaM Unit} {order : CpiMarshalOrder}
    {L : Ptr → CpiBufLayout} {program : AccountView} {ix : Ptr → ByteSlice} {next : SolanaM Unit}
    (programIn : program ∈ accs)
    (laid : ∀ buf : Ptr, buf.toNat + n.toNat = s.stackSp.toNat → CpiSafeBound.Quiet (stores buf) ∧
      Scratch (stores buf) ∧ (L buf).Fits buf s.stackSp ∧ (∀ e ∈ (L buf).entries, e.1 ∈ accs) ∧
      (∀ a ∈ (L buf).views, a ∈ accs) ∧ buf.toNat ≤ (ix buf).ptr.toNat ∧
      (ix buf).ptr.toNat + (ix buf).len.toNat ≤ s.stackSp.toNat)
    (keeps : ∀ buf : Ptr, buf.toNat + n.toNat = s.stackSp.toNat → Keeps s.stackSp (stores buf))
    (seeds : ∀ buf : Ptr, buf.toNat + n.toNat = s.stackSp.toNat →
      SeedsKept s.stackSp s.mem (L buf).groups (L buf).count)
    (rest : ∀ w, Holds accs w → Lowered n.toNat s w → Same C next w) :
    Same C (stackAlloc n >>= fun buf => stores buf >>= fun _ => marshalLayout order (L buf) program (ix buf) >>= fun _ =>
      sysInvokeSignedC (L buf).ixPtr (L buf).infosPtr (UInt64.ofNat (L buf).views.length) (L buf).groups
        (L buf).count >>= fun rc => SolanaM.require (rc == 0) rc >>= fun _ => next) s := by
  refine quiet_bind (stackAlloc_quiet n) fun buf t alloc slots => ?_
  obtain ⟨at_, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  rw [aligned] at at_
  have nat : buf.toNat + n.toNat = s.stackSp.toNat := by
    rw [at_, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]
    omega
  obtain ⟨quiet, scratch, fit, entries, views, dataLow, data⟩ := laid buf nat
  have cell := holds.stack
  refine quiet_bind quiet fun _ u stored _ => ?_
  have stays := scratch _ _ _ stored
  have held : Holds accs u := holds.of_same stays.input stays.slots (by
    rw [stays.stack]
    change buf.toNat ≤ _
    omega)
  refine call_then covers (accs := accs) (t := u) (lo := buf) (hi := s.stackSp) held fit stays.stack cell programIn
    entries views (by omega) dataLow (by omega)
    ((seeds buf nat).lower (Nat.le_refl _) fun a high _ => keeps buf nat _ _ _ stored a high)
    fun rc w holdsW sp _ untouched => ?_
  refine quiet_bind (require_quiet _ _) fun _ v required _ => ?_
  have same : v = w := by
    unfold SolanaM.require at required
    split at required
    · injection required with _ h
      exact h.symm
    · cases required
  subst same
  refine rest v holdsW ?_
  refine ⟨by rw [sp]; omega, by rw [sp]; omega, fun x high low => ?_⟩
  exact (untouched x high low).trans (keeps buf nat _ _ _ stored x high)

end LeanSVM.Verify.CpiSafeFrame

#eval LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.Verify.CpiSafeFrame."

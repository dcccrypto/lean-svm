import LeanSVM.Compiler.DataLenBoundsCpiTest
import LeanSVM.Verify.ChainExt

/-!
`CpiHostBounded` (the premise under which `ReadBoundsSafe` covers an entry with a CPI) is false for
`defaultCpiHandler`. A System `Transfer` of `2 ^ 41` lamports whose destination `lamports` pointer is slot 0's
`data_len` word is accepted, and slot 0's live `data_len` becomes `2 ^ 41`.
-/
namespace Witness.CpiHostBoundedDefault
open LeanSVM LeanSVM.Verify LeanSVM.Compiler LeanSVM.Compiler.DataLenBounds LeanSVM.SBPF LeanSVM.Compiler.CompileProofs LeanSVM.Compiler.DataLenBounds.Tests

/-- Zero except: two pinned account infos (`0x200000e80`), two metas (`0x200000f40`), the `SolInstruction`
(`0x200000f80`), `Transfer(2 ^ 41)` (`0x200000e40`), and a payer record at `0x4000001c8`. -/
def mem0 (a : UInt64) : UInt8 :=
  match a.toNat with
  -- payer record (signer, writable): key 1, lamports 2^41 at 0x400000208
  | 0x4000001c1 => 1 | 0x4000001c2 => 1 | 0x4000001c8 => 1 | 0x40000020d => 2
  -- destination record (writable): key 2 at 0x400000018, lamports word 0x400000058 (= slot 0's `data_len`)
  | 0x400000012 => 1 | 0x400000018 => 2
  -- instruction: program key (zero bytes) 0x200000e00, metas 0x200000f40, len 2, data 0x200000e40, len 12
  | 0x200000f81 => 0x0e | 0x200000f84 => 2
  | 0x200000f88 => 0x40 | 0x200000f89 => 0x0f | 0x200000f8c => 2 | 0x200000f90 => 2
  | 0x200000f98 => 0x40 | 0x200000f99 => 0x0e | 0x200000f9c => 2 | 0x200000fa0 => 12
  -- metas: payer (writable, signer), destination (writable)
  | 0x200000f40 => 0xc8 | 0x200000f41 => 0x01 | 0x200000f44 => 4 | 0x200000f48 => 1 | 0x200000f49 => 1
  | 0x200000f50 => 0x18 | 0x200000f54 => 4 | 0x200000f58 => 1
  -- data: tag 2, amount 2^41
  | 0x200000e40 => 2 | 0x200000e49 => 2
  -- payer info
  | 0x200000e80 => 0xc8 | 0x200000e81 => 0x01 | 0x200000e84 => 4
  | 0x200000e88 => 0x08 | 0x200000e89 => 0x02 | 0x200000e8c => 4
  | 0x200000e98 => 0x18 | 0x200000e99 => 0x02 | 0x200000e9c => 4
  | 0x200000ea0 => 0xe8 | 0x200000ea1 => 0x01 | 0x200000ea4 => 4
  | 0x200000eb0 => 1 | 0x200000eb1 => 1
  -- destination info
  | 0x200000eb8 => 0x18 | 0x200000ebc => 4
  | 0x200000ec0 => 0x58 | 0x200000ec4 => 4
  | 0x200000ed0 => 0x68 | 0x200000ed4 => 4
  | 0x200000ed8 => 0x38 | 0x200000edc => 4
  | 0x200000ee9 => 1
  | _ => 0

def host : SvmMeta := { cpiHandler := defaultCpiHandler }

def call : Option (UInt64 × (UInt64 → UInt8) × SvmMeta) :=
  solanaSyscallSem.call "sol_invoke_signed_c" (0x200000f80, 0x200000e80, 2, 0, 0) mem0 host

#eval (call.map fun r => (r.1, sampleSlot0.curDataLen r.2.1))
#eval cpiPrivilegesValid mem0 (decodeCpiInvocation mem0 0x200000f80 0x200000e80 2 0 0)
#eval cpiAccountInfosValid mem0 (decodeCpiInvocation mem0 0x200000f80 0x200000e80 2 0 0)
#eval (defaultCpiHandler mem0 (decodeCpiInvocation mem0 0x200000f80 0x200000e80 2 0 0)).1

theorem live_before : sampleLayout1.LiveBoundsIntact mem0 := by
  intro s hs
  simp only [sampleLayout1, List.mem_singleton] at hs
  subst hs
  decide +kernel

theorem data_len_after : call.map (fun r => (r.1, sampleSlot0.curDataLen r.2.1)) = some (0, 2 ^ 41) := by
  decide +kernel

theorem not_cpiHostBounded_default : ¬ CpiHostBounded sampleLayout1 host := by
  intro h
  have run := data_len_after
  cases hc : call with
  | none => rw [hc] at run; cases run
  | some r =>
    obtain ⟨rv, mem', md'⟩ := r
    rw [hc] at run
    have len : sampleSlot0.curDataLen mem' = 2 ^ 41 := (Prod.mk.inj (Option.some.inj run)).2
    have live := h _ _ host rv mem' md' rfl hc live_before sampleSlot0 (by simp [sampleLayout1])
    rw [len] at live
    exact absurd live (by decide)

/-! ### The same call under the caller-slot table that `serializeTx` installs -/

/-- Pinned table with the two real records of this memory: slot 0's lamports word (`0x400000008 + 72`) and the payer's. -/
def tbl : UInt64 → Option (Bool × Bool) := pinCpiCallerSlots fun p =>
  if p == 0x400000050 then some (false, true)
  else if p == 0x400000208 then some (true, true)
  else none

def hostPinned : SvmMeta := { cpiHandler := defaultCpiHandler, callerSlotPrivileges := tbl }

/-- With the table installed, the CPI naming slot 0's `data_len` word as `lamports` is rejected. -/
theorem pinned_table_rejects :
    (solanaSyscallSem.call "sol_invoke_signed_c" (0x200000f80, 0x200000e80, 2, 0, 0) mem0 hostPinned).isNone = true := by
  decide +kernel

#print axioms not_cpiHostBounded_default
#print axioms pinned_table_rejects
end Witness.CpiHostBoundedDefault

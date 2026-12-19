import LeanSVM.Input

/-!
Dependency-light base of `CheckedDispatch`: only the opcode-input predicate and the bind lemma that
`HandlerGuard` and the query layer use. Kept in a leaf module so those modules do not wait for the
compiler certification chain that `CheckedDispatch` imports. Names stay in `LeanSVM.Verify.CheckedDispatch`
(the namespace audit at the end of `CheckedDispatch` covers them).
-/
set_option autoImplicit false
namespace LeanSVM.Verify.CheckedDispatch
open LeanSVM LeanSVM.Input

/-- Parsed nonempty instruction buffer carrying opcode `op`. -/
def OpcodeInput (op : UInt8) (input : Ptr) (s : SvmState) : Prop :=
  ∃ (n : UInt64) (acc : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
    parseIxOnly input s = .ok (n, acc, ix, pid) s ∧ 1 ≤ ix.len.toNat ∧ s.readU8 ix.ptr = op
theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

end LeanSVM.Verify.CheckedDispatch

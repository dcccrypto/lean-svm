import LeanSVM.Verify.ChainExt

/-! Shared concrete fixtures and helpers for the `DslCalleeComp*` test suite, factored into a
lightweight leaf module so `DslCalleeCompSelfAuth` does not block behind the 10-module
`DslCalleeCompTest -> ... -> DslCalleeCompAuditTest` chain. -/
set_option autoImplicit false

namespace LeanSVM.Verify.DslCalleeCompTest

open LeanSVM

def mkMatcherData (fills vol : UInt64) : ByteArray :=
  ByteArray.mk ((u64ToLeBytes fills).toArray ++ (u64ToLeBytes vol).toArray)

def mkIxU64 (v : UInt64) : ByteArray :=
  ByteArray.mk (u64ToLeBytes v).toArray

end LeanSVM.Verify.DslCalleeCompTest

namespace LeanSVM.Verify.DslCalleeCompJointTest

open LeanSVM LeanSVM.Verify

def writeU64PairToByteArray (ba : ByteArray) (v0 v8 : UInt64) : ByteArray :=
  ByteArray.mk (Array.ofFn fun i : Fin ba.size =>
    if i.val < 8 then u64Byte v0 i.val
    else if i.val < 16 then u64Byte v8 (i.val - 8)
    else ba[i.val]!)

def updateAcctU64Pair (c : Chain) (k : Pubkey) (v0 v8 : UInt64) : Chain :=
  { c with
    accts := fun x =>
      if x == k then
        match c.accts k with
        | some a => some { a with data := writeU64PairToByteArray a.data v0 v8 }
        | none => none
      else c.accts x
    keysConsistent := by
      intro x a hx
      split at hx
      · next he =>
        cases hC : c.accts k with
        | none => simp [hC] at hx
        | some a0 =>
          simp only [hC, Option.some.injEq] at hx
          subst hx
          exact (c.keysConsistent k a0 hC).trans (beq_iff_eq.mp he).symm
      · exact c.keysConsistent x a hx }

end LeanSVM.Verify.DslCalleeCompJointTest

namespace LeanSVM.Verify.DslCalleeCompAuditTest

open LeanSVM LeanSVM.Verify

/-- Self-authority repeated-account CPI metas (`[vault, mint, dst, vault]` — `#34` pattern,
    explicitly NOT `Nodup`!). -/
def selfAuthVaultKey : Pubkey := ⟨0x501, 0, 0, 0⟩
def selfAuthMintKey  : Pubkey := ⟨0x502, 0, 0, 0⟩
def selfAuthDstKey   : Pubkey := ⟨0x503, 0, 0, 0⟩

def selfAuthRepeatedMetas : List TxAccMeta :=
  [⟨selfAuthVaultKey, true⟩, ⟨selfAuthMintKey, false⟩,
   ⟨selfAuthDstKey, true⟩, ⟨selfAuthVaultKey, false⟩]

/-- Proof that `selfAuthRepeatedMetas` genuinely repeats `selfAuthVaultKey` (NOT `Nodup`)! -/
theorem selfAuthRepeatedMetas_not_nodup :
    ¬ (selfAuthRepeatedMetas.map TxAccMeta.key).Nodup := by
  decide

end LeanSVM.Verify.DslCalleeCompAuditTest

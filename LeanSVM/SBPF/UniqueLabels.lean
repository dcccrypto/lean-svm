/-
  LeanSVM.SBPF.UniqueLabels (`lean-svm#173`): that no label occurs twice, for the kernel.

  `uniqueLabels` compares each name with every later one, and comparing strings costs the kernel time and
  memory. Here each name becomes a number once; `LabelTree.uniqueLabels_of_allNew` puts the numbers into a tree.
-/
import LeanSVM.SBPF.AssembleBridge
import LeanSVM.Verify.Hygiene

set_option autoImplicit false

namespace LeanSVM.SBPF.AssembleBridge

/-- A number for a list of bytes, different for different lists. -/
def byteCode : List UInt8 → Nat
  | [] => 0
  | b :: rest => Nat.add (Nat.add b.toNat 1) (Nat.mul 257 (byteCode rest))

/-- A number for a name, different for different names. It is made from the bytes: `String.toList` finds each
    character by its position, which takes the kernel time that grows with the square of the name's length. -/
def nameCode (name : String) : Nat := byteCode name.toByteArray.data.toList

private theorem byteCode_injective : ∀ a b : List UInt8, byteCode a = byteCode b → a = b
  | [], [], _ => rfl
  | [], c :: _, h => by simp only [byteCode, Nat.add_eq, Nat.mul_eq] at h; omega
  | c :: _, [], h => by simp only [byteCode, Nat.add_eq, Nat.mul_eq] at h; omega
  | c :: a, d :: b, h => by
    simp only [byteCode, Nat.add_eq, Nat.mul_eq] at h
    have hc := c.toNat_lt
    have hd := d.toNat_lt
    have h1 : c.toNat = d.toNat := by omega
    have h2 : byteCode a = byteCode b := by omega
    rw [UInt8.toNat_inj.mp h1, byteCode_injective a b h2]

theorem nameCode_injective {a b : String} (h : nameCode a = nameCode b) : a = b :=
  String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (byteCode_injective _ _ h)))

theorem uniqueLabels_of_nodup : ∀ l : List String, l.Nodup → uniqueLabels l = true
  | [], _ => rfl
  | x :: rest, h => by
    have ⟨hx, hn⟩ := List.nodup_cons.mp h
    simp only [uniqueLabels, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨by simpa using hx, uniqueLabels_of_nodup rest hn⟩

end LeanSVM.SBPF.AssembleBridge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.AssembleBridge.nameCode_injective"
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.AssembleBridge.uniqueLabels_of_nodup"

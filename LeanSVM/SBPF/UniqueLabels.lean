/-
  LeanSVM.SBPF.UniqueLabels (`lean-svm#173`): that no label occurs twice, for the kernel.

  `uniqueLabels` compares each name with every later one, and comparing strings costs the kernel time and
  memory. Here each name becomes a number once, and the numbers go into a search tree.
-/
import LeanSVM.SBPF.AssembleBridge
import LeanSVM.Verify.Hygiene
import Std.Data.TreeSet

set_option autoImplicit false

namespace LeanSVM.SBPF.AssembleBridge

/-- A number for a string, different for different strings. -/
def nameCode : List Char → Nat
  | [] => 0
  | c :: rest => c.toNat + 1 + 0x200000 * nameCode rest

/-- A number for a list of bytes, different for different lists. -/
def byteCode : List UInt8 → Nat
  | [] => 0
  | b :: rest => Nat.add (Nat.add b.toNat 1) (Nat.mul 257 (byteCode rest))

/-- A number for a name, different for different names. It is made from the bytes: `String.toList` finds each
    character by its position, which takes the kernel time that grows with the square of the name's length. -/
def byteName (name : String) : Nat := byteCode name.toByteArray.data.toList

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

theorem byteName_injective {a b : String} (h : byteName a = byteName b) : a = b :=
  String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (byteCode_injective _ _ h)))

/-- No number of the list is in `seen` or occurs twice in the list. -/
def allFresh : List Nat → Std.TreeSet Nat → Bool
  | [], _ => true
  | x :: rest, seen => !seen.contains x && allFresh rest (seen.insert x)

private theorem char_toNat_lt (c : Char) : c.toNat + 1 < 0x200000 := by
  have h : c.toNat < 0x110000 := by
    have := c.valid
    simp only [Char.toNat, UInt32.isValidChar, Nat.isValidChar] at this ⊢
    omega
  omega

theorem nameCode_injective : ∀ a b : List Char, nameCode a = nameCode b → a = b
  | [], [], _ => rfl
  | [], c :: _, h => by simp only [nameCode] at h; omega
  | c :: _, [], h => by simp only [nameCode] at h; omega
  | c :: a, d :: b, h => by
    simp only [nameCode] at h
    have hc := char_toNat_lt c
    have hd := char_toNat_lt d
    have h1 : c.toNat = d.toNat := by omega
    have h2 : nameCode a = nameCode b := by omega
    rw [Char.toNat_inj.mp h1, nameCode_injective a b h2]

private theorem nodup_of_allFresh :
    ∀ (l : List Nat) (seen : Std.TreeSet Nat), allFresh l seen = true → l.Nodup ∧ ∀ x ∈ l, ¬ x ∈ seen
  | [], _, _ => ⟨List.nodup_nil, fun _ h => nomatch h⟩
  | x :: rest, seen, h => by
    simp only [allFresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hx, hrest⟩ := h
    have ⟨hn, hf⟩ := nodup_of_allFresh rest (seen.insert x) hrest
    have hx' : ¬ x ∈ seen := by
      rw [← Std.TreeSet.contains_iff_mem, hx]
      exact Bool.false_ne_true
    refine ⟨List.nodup_cons.mpr ⟨fun hm => hf x hm (Std.TreeSet.mem_insert_self), hn⟩, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx'
    · exact fun hs => hf y hy (Std.TreeSet.mem_insert.mpr (Or.inr hs))

theorem uniqueLabels_of_nodup : ∀ l : List String, l.Nodup → uniqueLabels l = true
  | [], _ => rfl
  | x :: rest, h => by
    have ⟨hx, hn⟩ := List.nodup_cons.mp h
    simp only [uniqueLabels, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨by simpa using hx, uniqueLabels_of_nodup rest hn⟩

theorem uniqueLabels_of_allFresh (names : List String)
    (h : allFresh (names.map fun s => nameCode s.toList) ∅ = true) : uniqueLabels names = true := by
  apply uniqueLabels_of_nodup
  have hn := (nodup_of_allFresh _ _ h).1
  exact hn.of_map _ fun a b hab he => hab (congrArg (fun s : String => nameCode s.toList) he)

end LeanSVM.SBPF.AssembleBridge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "LeanSVM.SBPF.AssembleBridge.uniqueLabels_of_allFresh"

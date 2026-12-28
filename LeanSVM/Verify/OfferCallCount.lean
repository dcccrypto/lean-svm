import LeanSVM.Verify.OfferCallModel

/-!
# The count of used records after the ask loop of an `OfferCall` (`lean-svm#188`)
-/
set_option autoImplicit false
namespace LeanSVM.Verify.OfferCall.Join
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.VerifiedHandler
open LeanSVM.Verify.PassedWalk (Window Table countUsed)
open LeanSVM.Verify.OfferCall.OfferCall

variable {n : Nat}

theorem countUsed_run {t : Table n} {s : SvmState} {head : Ptr} {d : ByteArray} (w : Window s head d)
    (holds : Inside t d) (z : Shape t) :
    countUsed (head + t.first + t.used) t.size t.count 0 s =
      .ok (UInt64.ofNat ((List.range t.count.toNat).countP (inUse t d))) s :=
  PassedWalk.countUsed_table t w holds z.used

/-- One of the two checks after the loop, in front of `k`. `found` is what the frame word says. -/
theorem counted {t : Table n} {s : SvmState} {head run : Ptr} {d : ByteArray} (w : Window s head d)
    (holds : Inside t d) (z : Shape t) {off err : UInt64} {found : Nat} (small : found < 2 ^ 64)
    (word : s.readU64 (run + off) = UInt64.ofNat found) {all : Bool} {k : SolanaM Unit} :
    (if all = true then (countUsed (head + t.first + t.used) t.size t.count 0 >>= fun used =>
        loadU64 run off >>= fun v => SolanaM.require (used == v) err >>= fun _ => k) else k) s =
      if (all && (List.range t.count.toNat).countP (inUse t d) != found) = true then .err err s else k s := by
  cases all with
  | false => rfl
  | true =>
    have load : loadU64 run off s = .ok (UInt64.ofNat found) s := by
      rw [← word]
      rfl
    have few : (List.range t.count.toNat).countP (inUse t d) < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans List.countP_le_length (Nat.le_of_eq List.length_range)) t.count.toNat_lt
    rw [ite_eq_left rfl, CheckedDispatch.bind_ok (countUsed_run w holds z), CheckedDispatch.bind_ok load]
    by_cases same : (List.range t.count.toNat).countP (inUse t d) = found
    · rw [same]
      simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      rfl
    · have no : (UInt64.ofNat ((List.range t.count.toNat).countP (inUse t d)) == UInt64.ofNat found) = false := by
        refine beq_eq_false_iff_ne.mpr fun eq => same ?_
        have := congrArg UInt64.toNat eq
        rwa [UInt64.toNat_ofNat_of_lt' few, UInt64.toNat_ofNat_of_lt' small] at this
      have yes : (true && (List.range t.count.toNat).countP (inUse t d) != found) = true := by simpa using same
      rw [no, ite_eq_left yes]
      rfl

end LeanSVM.Verify.OfferCall.Join

import Mathlib
open Ordinal Order
open scoped Ordinal Cardinal
noncomputable section
namespace Arche.Lessons.OrdinalSets.ClosedUnderSums
lemma powers (d : Ordinal) (b c : Ordinal) (hb : b < ω ^ d) (hc : c < ω ^ d) :
    b + c < ω ^ d := by
  rcases eq_or_ne d 0 with rfl|hd
  · rw [opow_zero] at *
    have bz : b = 0 := by simpa using hb
    simpa [bz] using hc
  obtain ⟨e,he,n,hn⟩ := (lt_omega0_opow hd).mp (max_lt hb hc)
  have both := max_lt_iff.mp hn
  refine lt_of_le_of_lt (add_le_add both.1.le both.2.le) ?_
  rw [← mul_add, ← Nat.cast_add]
  exact opow_mul_lt_opow (natCast_lt_omega0 _) he

lemma split (a : Ordinal) (ha : 0 < a) (h : ¬ ∃ d : Ordinal, a = ω ^ d) :
    ∃ b c : Ordinal, b < a ∧ c < a ∧ b + c = a := by
  let e := Ordinal.log ω a
  let p := (ω : Ordinal) ^ e
  have pn : p ≠ 0 := (opow_pos _ omega0_pos).ne'
  have lo : p ≤ a := opow_log_le_self _ ha.ne'
  have strict := lo.lt_of_ne (fun eq => h ⟨e,eq.symm⟩)
  have digits : 1 ≤ a / p := one_le_iff_pos.mpr ((Ordinal.div_pos pn).mpr lo)
  have finite : a / p < ω := div_opow_log_lt _ one_lt_omega0
  obtain ⟨n,hn⟩ := lt_omega0.mp finite
  cases n with
  | zero => simp [hn] at digits
  | succ k =>
    have eq := Ordinal.div_add_mod a p
    rw [hn, Nat.cast_succ, mul_add_one] at eq
    refine ⟨p,p * k + a % p,strict,?_,?_⟩
    · exact lt_of_lt_of_eq ((add_lt_add_iff_left _).mpr (Ordinal.mod_lt a pn) |>.trans_le
        (le_self_add : p * k + p ≤ p * k + p + a % p)) eq
    · rw [← add_assoc, ← mul_one_add, ← Nat.cast_one, ← Nat.cast_add,
        Nat.add_comm, Nat.cast_add, Nat.cast_one, mul_add_one]
      exact eq

/-- x.logic.sets.closed-under-sums.solution. Characterisation for positive ordinals. -/
theorem closed (a : Ordinal) (ha : 0 < a) :
    (∀ b c : Ordinal, b < a → c < a → b + c < a) ↔ ∃ d : Ordinal, a = ω ^ d := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨b,c,hb,hc,eq⟩ := split a ha hn
    exact (h b c hb hc).ne eq
  · rintro ⟨d,rfl⟩
    exact powers d


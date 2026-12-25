import Arche.Lessons.Next.N1Cancel.WrongFormula

set_option autoImplicit false

namespace Arche.Developments.ALostMark.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.cancel.power-additive.a-lost-mark`, stated under
"Are there others?".
-/

open Polynomial Arche.Lessons.Next.N1Cancel.WrongFormula

/-- The claim `m4`. In the second part `n / q` is a whole number, as `q` divides `n`. -/
theorem certificate :
    (∀ q n : ℕ, q.Prime → 2 ≤ n → (X + 1 : (ZMod q)[X]) ^ n = X ^ n + 1 →
      ∃ j, 1 ≤ j ∧ n = q ^ j) ∧
    (∀ q n j : ℕ, q.Prime → 1 ≤ j → n = q ^ j →
      q ∣ n.choose (n / q) ∧ ¬ q ^ 2 ∣ n.choose (n / q)) ∧
    (X + 1 : (ZMod 3)[X]) ^ 12 ≠ X ^ 12 + 1 := by
  refine ⟨fun q n hq hn h => ?_, fun q n j hq hj hn => ?_, fun h => ?_⟩
  · exact step3.{0} q n hn (fun R _ _ a b =>
      expand q n hn (CharP.cast_eq_zero R q) (compare q n h) a b) q hq dvd_rfl
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hpos : 0 < q ^ i := pow_pos hq.pos i
    have hlt : q ^ i < q ^ (i + 1) := Nat.pow_lt_pow_right hq.one_lt (by omega)
    have hk : n / q = q ^ i := by rw [hn, pow_succ, Nat.mul_div_cancel _ hq.pos]
    have hc : (q ^ (i + 1)).choose (q ^ i) = q * (q ^ (i + 1) - 1).choose (q ^ i - 1) := by
      have e := Nat.add_one_mul_choose_eq (q ^ (i + 1) - 1) (q ^ i - 1)
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at e
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      rw [← e, pow_succ]
      ring
    rw [hk, hn, hc]
    refine ⟨dvd_mul_right _ _, fun h => ?_⟩
    rw [sq] at h
    have h1 := Nat.dvd_of_mul_dvd_mul_left hq.pos h
    have h2 := (no_factor q (i + 1) hq (q ^ i - 1) (by omega)).2
    have h3 := (hq.dvd_iff_one_le_factorization (Nat.choose_pos (by omega)).ne').mp h1
    omega
  · exact absurd (compare 3 12 h 3 (by norm_num) (by norm_num)) (by decide)

end Arche.Developments.ALostMark.Claim4

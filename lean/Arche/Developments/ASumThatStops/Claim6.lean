import Mathlib.Algebra.Ring.GeomSum

set_option autoImplicit false

namespace Arche.Developments.ASumThatStops.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.cancel.paths.a-sum-that-stops`, stated in the two parts
of "The sum that stops, with nothing in front of you".
-/

/-- The claim `m6`. The ring need not be commutative, `S` is the sum of the `a^k` for `k < n`, and
`b` is a unit with the inverse `b⁻¹`. The first part is the one that the problem asks for first:
`S` is the inverse of `1 - a` on both sides. -/
theorem certificate (R : Type*) [Ring R] (a : R) (n : ℕ) (_ : 1 ≤ n) (ha : a ^ n = 0) (b : Rˣ) :
    let S := ∑ k ∈ Finset.range n, a ^ k
    ((1 - a) * S = 1 ∧ S * (1 - a) = 1) ∧
    ((1 + a) * ∑ k ∈ Finset.range n, (-a) ^ k = 1 ∧
      (∑ k ∈ Finset.range n, (-a) ^ k) * (1 + a) = 1) ∧
    ((1 - b * a * ↑b⁻¹) * (b * S * ↑b⁻¹) = 1 ∧ (b * S * ↑b⁻¹) * (1 - b * a * ↑b⁻¹) = 1) := by
  intro S
  have h1 : (1 - a) * S = 1 := by rw [mul_neg_geom_sum, ha, sub_zero]
  have h2 : S * (1 - a) = 1 := by rw [geom_sum_mul_neg, ha, sub_zero]
  have hn : (-a) ^ n = 0 := by rw [neg_pow, ha, mul_zero]
  have hb : 1 - b * a * ↑b⁻¹ = b * (1 - a) * (↑b⁻¹ : R) := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
  refine ⟨⟨h1, h2⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have := mul_neg_geom_sum (-a) n
    rwa [hn, sub_zero, sub_neg_eq_add] at this
  · have := geom_sum_mul_neg (-a) n
    rwa [hn, sub_zero, sub_neg_eq_add] at this
  · calc _ = b * (1 - a) * ((↑b⁻¹ : R) * b) * S * ↑b⁻¹ := by rw [hb]; simp only [mul_assoc]
      _ = 1 := by rw [Units.inv_mul, mul_one, mul_assoc (b : R), h1, mul_one, Units.mul_inv]
  · calc _ = b * S * ((↑b⁻¹ : R) * b) * (1 - a) * ↑b⁻¹ := by rw [hb]; simp only [mul_assoc]
      _ = 1 := by rw [Units.inv_mul, mul_one, mul_assoc (b : R), h2, mul_one, Units.mul_inv]

end Arche.Developments.ASumThatStops.Claim6

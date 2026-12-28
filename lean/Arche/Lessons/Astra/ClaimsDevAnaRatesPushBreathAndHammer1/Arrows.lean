import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer1.Arrows

open Complex
open Real (pi)

noncomputable def puffs (r α : ℝ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, (r : ℂ) * Complex.exp (k * (α * I))

private lemma powers (r α : ℝ) (n : ℕ) :
    puffs r α n = (r : ℂ) * ∑ k ∈ Finset.range n, Complex.exp (α * I) ^ k := by
  simp only [puffs, Complex.exp_natCast_mul, Finset.mul_sum]

private lemma turn (α : ℝ) :
    Complex.exp (α * I) = 1 ↔ ∃ j : ℤ, α = j * (2 * pi) := by
  simp only [Complex.exp_eq_one_iff, ← mul_assoc, mul_left_inj' I_ne_zero]
  norm_cast

theorem m1 (r : ℝ) (hr : 0 < r) :
    (∀ α : ℝ, (¬ ∃ j : ℤ, α = j * (2 * pi)) → ∀ n : ℕ,
      ‖puffs r α n - (r : ℂ) / (1 - Complex.exp (α * I))‖ =
        r / ‖1 - Complex.exp (α * I)‖) ∧
    puffs r (2 * pi / 10) 10 = 0 ∧
    (∀ α : ℝ, (∃ j : ℤ, α = j * (2 * pi)) → ∀ n : ℕ, puffs r α n = n * (r : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α hα n
    have h := mt (turn α).mp hα
    rw [powers, geom_sum_eq h]
    have e (z : ℂ) (hz : z ≠ 1) :
        (r : ℂ) * ((z ^ n - 1) / (z - 1)) - r / (1 - z) =
          -(r / (1 - z) * z ^ n) := by
      rw [← neg_sub z 1]
      field_simp [sub_ne_zero.mpr hz]
      ring
    rw [e _ h, norm_neg, norm_mul, norm_div, norm_pow, norm_exp_ofReal_mul_I,
      one_pow, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hr]
  · have h : Complex.exp (↑(2 * pi / 10 : ℝ) * I) ≠ 1 := by
      have hh := Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := 1) (N := 10) (by decide)
      push_cast
      norm_num at hh
      rw [div_mul_eq_mul_div]
      exact hh
    rw [powers, geom_sum_eq h, ← Complex.exp_natCast_mul]
    push_cast
    rw [show (10 : ℂ) * (2 * pi / 10 * I) = 2 * pi * I by ring, exp_two_pi_mul_I]
    simp
  · intro α h n
    rw [powers, (turn α).mpr h]
    simp [mul_comm]

theorem m2 (r : ℝ) (n : ℕ) :
    (Even n → puffs r pi n = 0) ∧ (Odd n → puffs r pi n = r) := by
  rw [powers, exp_pi_mul_I, geom_sum_eq (by norm_num : (-1 : ℂ) ≠ 1)]
  constructor
  · intro h
    simp [h.neg_one_pow]
  · intro h
    rw [h.neg_one_pow]
    ring

end Arche.Lessons.Astra.ClaimsDevAnaRatesPushBreathAndHammer1.Arrows

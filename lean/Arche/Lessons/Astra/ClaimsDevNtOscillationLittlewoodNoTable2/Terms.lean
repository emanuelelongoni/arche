import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-! The three-term square, including uniqueness over complex coefficients. -/
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable2.Terms

open Complex
open scoped Real ComplexConjugate

def wave (u : ℝ) : ℂ := exp (u * I)

private lemma product (u v : ℝ) : wave u * conj (wave v) = wave (u - v) := by
  simp only [wave, ← exp_conj, map_mul, conj_ofReal, conj_I, ← exp_add, ofReal_sub]
  congr 1
  ring

private lemma zero : wave 0 = 1 := by simp [wave]

private lemma square (u : ℝ) :
    (↑(‖1 + wave u + wave (2*u)‖ ^ 2) : ℂ) =
      3 + 2 * (wave u + wave (-u)) + (wave (2*u) + wave (-(2*u))) := by
  rw [← normSq_eq_norm_sq, ← mul_conj, ← zero]
  simp only [map_add, add_mul, mul_add, product, sub_self, zero_sub, sub_zero,
    show u - 2*u = -u by ring, show 2*u - u = u by ring]
  rw [zero]
  ring

private lemma pair (u : ℝ) : wave u + wave (-u) = 2 * (Real.cos u : ℂ) := by
  simp only [wave, exp_mul_I, ofReal_neg, cos_neg, sin_neg, ofReal_cos]
  ring

/-- All four coefficients are forced by the identity for every real argument. -/
theorem certificate (a b c d : ℂ) :
    (∀ u : ℝ, (↑(‖1 + wave u + wave (2*u)‖ ^ 2) : ℂ) =
      a + b * (wave u + wave (-u)) + c * (wave (2*u) + wave (-(2*u))) +
        d * (wave (3*u) + wave (-(3*u)))) ↔
    a = 3 ∧ b = 2 ∧ c = 1 ∧ d = 0 := by
  constructor
  · intro h
    simp only [square, pair, Real.cos_two_mul, Real.cos_three_mul] at h
    have A := h 0
    have B := h π
    have C := h (π / 2)
    have D := h (π / 3)
    norm_num [Real.cos_pi_div_two, Real.cos_pi_div_three] at A B C D
    have ha : a = 3 := by linear_combination -(A + B + 2*C) / 4
    have hc : c = 1 := by linear_combination -(A + B - 2*C) / 8
    subst a c
    refine ⟨rfl, ?_, rfl, ?_⟩
    · linear_combination -(A + D) / 3
    · linear_combination -(A - 2*D) / 6
  · rintro ⟨rfl, rfl, rfl, rfl⟩ u
    rw [square, one_mul, zero_mul, add_zero]

end Arche.Lessons.Astra.ClaimsDevNtOscillationLittlewoodNoTable2.Terms

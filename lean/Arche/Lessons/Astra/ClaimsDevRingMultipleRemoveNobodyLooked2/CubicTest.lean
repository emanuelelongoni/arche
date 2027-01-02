import Mathlib
open Polynomial
namespace Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked2.CubicTest

theorem cubics_with_a_double_root (q : ℚ) :
    ((∃ x : ℂ, (X - C x)^2 ∣ (X^3 - 12*X + C (q : ℂ))) ↔ q = 16 ∨ q = -16) ∧
    derivative (X^3 - 12*X + C (q : ℂ)) = 3*(X-2)*(X+2) ∧
    (X^3 - 12*X + C q).eval 2 = q - 16 ∧
    (X^3 - 12*X + C q).eval (-2) = q + 16 ∧
    (∀ p : ℚ, (⟨1, 0, p, q⟩ : Cubic ℚ).discr = -4*p^3 - 27*q^2) ∧
    (⟨1, 0, -12, q⟩ : Cubic ℚ).discr = 27*(256-q^2) := by
  have der : derivative (X^3 - 12*X + C (q : ℂ)) = 3*(X-2)*(X+2) := by
    simp [derivative_pow, derivative_mul, map_ofNat]
    ring
  refine ⟨?_, der, ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨x, h⟩
      have d := pow_sub_one_dvd_derivative_of_pow_dvd h
      have r := (dvd_pow_self (X - C x) (by decide : (2 : ℕ) ≠ 0)).trans h
      rw [der, show (2 : ℕ) - 1 = 1 from rfl, pow_one, dvd_iff_isRoot] at d
      rw [dvd_iff_isRoot] at r
      norm_num [IsRoot, map_ofNat, mul_eq_zero] at d r
      rcases d with u | u
      · left
        rw [sub_eq_zero.mp u] at r
        exact_mod_cast (show (q : ℂ) = 16 by linear_combination r)
      · right
        rw [eq_neg_of_add_eq_zero_left u] at r
        exact_mod_cast (show (q : ℂ) = -16 by linear_combination r)
    · rintro (rfl | rfl)
      · exact ⟨2, X+4, by simp only [Rat.cast_ofNat, map_ofNat]; ring⟩
      · exact ⟨-2, X-4, by simp only [Rat.cast_neg, Rat.cast_ofNat, map_neg, map_ofNat]; ring⟩
  all_goals intros; simp [Cubic.discr]
  all_goals ring

end Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked2.CubicTest

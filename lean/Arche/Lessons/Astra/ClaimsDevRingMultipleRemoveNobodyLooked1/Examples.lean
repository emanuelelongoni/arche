import Mathlib
open Polynomial
namespace Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked1.Examples

theorem opening :
    let f : ℚ[X] := X^5 - X^4 - 3*X^3 + X^2 + 3*X + 1
    let g : ℚ[X] := X^2 - X - 1
    f = g^2 * (X+1) ∧ g ∣ f ∧ g ∣ derivative f ∧
    ∀ d : ℚ[X], d ∣ f → d ∣ derivative f → d ∣ g := by
  intro f g
  have e : f = g^2 * (X+1) := by unfold f g; ring
  have de : derivative f = g * (5*X^2 + X - 3) := by
    rw [e, derivative_mul, derivative_pow]
    simp [g, derivative_pow]
    rw [map_ofNat]
    ring
  refine ⟨e, ⟨g*(X+1), by rw [e]; ring⟩, ⟨_, de⟩, ?_⟩
  intro d a b
  have z : (C (1/10 : ℚ)) * ((53 - 85*X) * f +
      (17*X^2 - 14*X - 21) * derivative f) = g := by
    rw [de, e]
    have cc : (C (1/10 : ℚ)) * 10 = 1 := by
      rw [← map_ofNat C 10, ← map_mul]; norm_num
    unfold g
    linear_combination (X^2 - X - 1) * cc
  exact z ▸ (dvd_add (a.mul_left _) (b.mul_left _)).mul_left _


/-- The two multiple roots are already rational, and the same test works
in every characteristic-zero extension. -/
theorem critical_cubic (q : ℚ) :
    (X^3 - 3*X + 2 : ℚ[X]) = (X-1)^2 * (X+2) ∧
    (X^3 - 3*X - 2 : ℚ[X]) = (X+1)^2 * (X-2) ∧
    ∀ (E : Type*) [Field E] [CharZero E],
      (∃ x : E, (X - C x)^2 ∣ (X^3 - 3*X + C (q : E))) ↔ q = 2 ∨ q = -2 := by
  refine ⟨by ring, by ring, ?_⟩
  intro E _ _
  constructor
  · rintro ⟨x, h⟩
    have d := pow_sub_one_dvd_derivative_of_pow_dvd h
    have r := (dvd_pow_self (X - C x) (by decide : (2 : ℕ) ≠ 0)).trans h
    rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one, dvd_iff_isRoot] at d
    rw [dvd_iff_isRoot] at r
    simp [IsRoot, derivative_pow, derivative_mul, map_ofNat] at d r
    have e : (x-1)*(x+1) = 0 := by linear_combination d / 3
    rcases mul_eq_zero.mp e with u | u
    · left
      rw [sub_eq_zero.mp u] at r
      exact_mod_cast (show (q : E) = 2 by linear_combination r)
    · right
      rw [eq_neg_of_add_eq_zero_left u] at r
      exact_mod_cast (show (q : E) = -2 by linear_combination r)
  · rintro (rfl | rfl)
    · exact ⟨1, X+2, by simp only [Rat.cast_ofNat, map_one, map_ofNat]; ring⟩
    · exact ⟨-1, X-2, by simp only [Rat.cast_neg, Rat.cast_ofNat, map_neg, map_one, map_ofNat]; ring⟩

end Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked1.Examples

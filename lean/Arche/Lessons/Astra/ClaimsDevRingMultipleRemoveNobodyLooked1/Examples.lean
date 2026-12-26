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

end Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked1.Examples

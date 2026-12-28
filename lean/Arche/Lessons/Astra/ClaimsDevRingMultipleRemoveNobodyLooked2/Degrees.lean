import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic
namespace Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked2.Degrees
open Polynomial

/-- The nonzero rational scale clears denominators from a Bézout identity. -/
private theorem certify (f d a b t u : ℚ[X]) (k : ℚ) (hk : k ≠ 0) (hd : d.Monic)
    (hf : f = d * t) (hp : derivative f = d * u) (bez : a*f + b*derivative f = C k * d) :
    gcd f (derivative f) = d := by
  have dvd : gcd f (derivative f) ∣ C k * d := by
    rw [← bez]
    exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (gcd_dvd_right _ _) _)
  have unit := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hk)
  exact (gcd_eq_normalize (unit.dvd_mul_left.mp dvd)
    (dvd_gcd ⟨_, hf⟩ ⟨_, hp⟩)).trans hd.normalize_eq_self

theorem degree_of_the_divisor :
    let D : ℚ[X] → ℚ[X] := fun f => gcd f (derivative f)
    (D (X ^ 5)).degree = 4 ∧
    (D (X ^ 4 + 1)).degree = 0 ∧
    (D ((X ^ 2 + 1)^2 * (X - 3)^2)).degree = 3 := by
  intro D
  have h₁ : D (X ^ 5) = X ^ 4 := by
    apply certify _ _ 0 1 X 5 5 (by norm_num) (by monicity!) (by ring)
    all_goals simp [derivative_pow, map_ofNat]
    ring
  have h₂ : D (X ^ 4 + 1) = 1 := by
    apply certify _ _ 4 (-X) (X ^ 4 + 1) (4 * X^3) 4 (by norm_num) monic_one (by ring)
    all_goals simp [derivative_pow, map_ofNat]
    ring
  have h₃ : D ((X ^ 2 + 1)^2 * (X - 3)^2) = (X ^ 2 + 1) * (X - 3) := by
    apply certify _ _ (18*X - 72) (-3*X^2 + 15*X - 8)
      ((X^2 + 1) * (X - 3)) (6*X^2 - 12*X + 2) 200 (by norm_num) (by monicity!) (by ring)
    all_goals simp [derivative_mul, derivative_pow, map_ofNat]
    all_goals ring
  rw [h₁, h₂, h₃, degree_X_pow, degree_one, degree_mul]
  have hq : (X^2 + 1 : ℚ[X]).degree = 2 := by compute_degree!
  have hl : (X - 3 : ℚ[X]).degree = 1 := by compute_degree!
  rw [hq, hl]
  norm_num

end Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked2.Degrees

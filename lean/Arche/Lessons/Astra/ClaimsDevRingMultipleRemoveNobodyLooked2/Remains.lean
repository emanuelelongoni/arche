import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic
namespace Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked2.Remains
open Polynomial

theorem what_remains :
    let f : ℚ[X] := (X - 1)^3 * (X + 2) * (X^2 + 1)^2
    let D := gcd f (derivative f)
    D.Monic ∧ D = (X - 1)^2 * (X^2 + 1) ∧
      f / D = (X - 1) * (X + 2) * (X^2 + 1) ∧
      f / D ≠ (X - 1)^2 * (X^2 + 1) ∧ f / D ≠ (X - 1) * (X + 2) ∧ f / D ≠ X + 2 := by
  intro f D
  let d : ℚ[X] := (X - 1)^2 * (X^2 + 1)
  have hd : d.Monic := by unfold d; monicity!
  have hf : f = d * ((X - 1) * (X + 2) * (X^2 + 1)) := by unfold f d; ring
  have hp : derivative f = d * (8*X^3 + 9*X^2 - 4*X + 5) := by
    unfold f d
    simp [derivative_mul, derivative_pow, map_ofNat]
    ring
  -- Clearing denominators from a Bézout identity.
  have bez : (272*X^2 - 358*X - 2915) * f +
      (-34*X^3 + 49*X^2 + 371*X - 86) * derivative f = 5400 * d := by
    rw [hp, hf]
    ring
  have dvd : D ∣ 5400 * d := by
    rw [← bez]
    exact dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (gcd_dvd_right _ _) _)
  have unit : IsUnit (5400 : ℚ[X]) := by
    simpa only [map_ofNat] using (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num : (5400 : ℚ) ≠ 0)))
  have eq : D = d := (gcd_eq_normalize (unit.dvd_mul_left.mp dvd)
    (dvd_gcd ⟨_, hf⟩ ⟨_, hp⟩)).trans hd.normalize_eq_self
  rw [eq]
  have hq : f / d = (X - 1) * (X + 2) * (X^2 + 1) :=
    mul_left_cancel₀ hd.ne_zero ((EuclideanDomain.mul_div_cancel' hd.ne_zero ⟨_, hf⟩).trans hf)
  rw [hq]
  refine ⟨hd, rfl, rfl, ?_, ?_, ?_⟩ <;> intro e <;>
    have h := congrArg (eval (2 : ℚ)) e <;> norm_num at h

end Arche.Lessons.Astra.ClaimsDevRingMultipleRemoveNobodyLooked2.Remains

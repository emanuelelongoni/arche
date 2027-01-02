import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalFieldsARealOne2.Mirrors

open Matrix

abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R
def D (R : Type*) [CommRing R] : Mat R := !![1, 0; 0, -1]
def E (R : Type*) [CommRing R] : Mat R := !![0, 1; 1, 0]

lemma over_field (K : Type*) [Field K] [CharZero K] : IsConj (D K) (E K) := by
  let P : Mat K := !![1, 1; 1, -1]
  have unit : IsUnit P := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    norm_num [P, det_fin_two]
  have eq : P * D K = E K * P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, D, E, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨unit.unit, eq⟩

lemma columns (P : Mat ℤ) (eq : E ℤ * P = P * D ℤ) :
    (P 1 0 = P 0 0 ∧ P 1 1 = -P 0 1) ∧ 2 ∣ P.det := by
  have h := congrArg (fun M : Mat ℤ => M 0 0) eq
  have k := congrArg (fun M : Mat ℤ => M 0 1) eq
  simp [D, E, Matrix.mul_apply, Fin.sum_univ_two] at h k
  refine ⟨⟨h, k⟩, -(P 0 0 * P 0 1), ?_⟩
  rw [det_fin_two, h, k]
  ring

theorem two_reflections :
    IsConj (D ℚ) (E ℚ) ∧ IsConj (D ℝ) (E ℝ) ∧ ¬IsConj (D ℤ) (E ℤ) ∧
    ∀ P : Mat ℤ, E ℤ * P = P * D ℤ →
      (P 1 0 = P 0 0 ∧ P 1 1 = -P 0 1) ∧ 2 ∣ P.det := by
  refine ⟨over_field ℚ, over_field ℝ, ?_, columns⟩
  rintro ⟨u, hu⟩
  have he := (columns u.val hu.eq.symm).2
  have hd := Int.isUnit_iff.mp ((isUnit_iff_isUnit_det _).mp u.isUnit)
  omega

end Arche.Lessons.Astra.ClaimsDevLinCanonicalFieldsARealOne2.Mirrors

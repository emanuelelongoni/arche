import Arche.Lessons.CharPoly.Minimal
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.FourZeros.Claim3

open Polynomial

/-!
Certificate for the claim `m3` of `dev.lin.annihilate.own.four-zeros`, stated in the section "How
far from the smallest?".
-/

/-- The value of `(t - 2)(t - 3)` at `A` is `(A - 2I)(A - 3I)`. -/
theorem aeval_short (A : Matrix (Fin 3) (Fin 3) ℝ) :
    aeval A ((X - C 2) * (X - C 3) : ℝ[X]) = (A - (2 : ℝ) • 1) * (A - (3 : ℝ) • 1) := by
  simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]

/-- The two candidates: the minimal polynomial is `(t - 2)(t - 3)` or `(t - 2)²(t - 3)`. -/
theorem candidates {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : A.charpoly = (X - C 2) ^ 2 * (X - C 3)) :
    minpoly ℝ A = (X - C 2) * (X - C 3) ∨ minpoly ℝ A = (X - C 2) ^ 2 * (X - C 3) := by
  obtain ⟨hdvd, -, -, hroot⟩ := Arche.Lessons.CharPoly.Minimal.minimal A
  have hmon : (minpoly ℝ A).Monic := minpoly.monic A.isIntegral
  have h2 : X - C 2 ∣ minpoly ℝ A := dvd_iff_isRoot.2 ((hroot 2).2 (by simp [h]))
  have h3 : X - C 3 ∣ minpoly ℝ A := dvd_iff_isRoot.2 ((hroot 3).2 (by simp [h]))
  have hcop : IsCoprime (X - C 2 : ℝ[X]) (X - C 3) :=
    isCoprime_X_sub_C_of_isUnit_sub (by norm_num)
  obtain ⟨q, hq⟩ := hcop.mul_dvd h2 h3
  have hm : ((X - C 2) * (X - C 3) : ℝ[X]).Monic := (monic_X_sub_C 2).mul (monic_X_sub_C 3)
  have hqm : q.Monic := hm.of_mul_monic_left (hq ▸ hmon)
  have hq2 : q ∣ X - C 2 := by
    rw [h, hq, show ((X - C 2) ^ 2 * (X - C 3) : ℝ[X]) =
      (X - C 2) * (X - C 3) * (X - C 2) by ring] at hdvd
    exact (mul_dvd_mul_iff_left hm.ne_zero).1 hdvd
  rcases (irreducible_X_sub_C (2 : ℝ)).dvd_iff.1 hq2 with hu | ha
  · left
    rw [hq, hqm.eq_one_of_isUnit hu, mul_one]
  · right
    rw [hq, ← eq_of_monic_of_associated (monic_X_sub_C 2) hqm ha]
    ring

/-- A matrix for the first case: diagonal, with the entries `2, 2, 3`. -/
def D : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; 0, 2, 0; 0, 0, 3]

/-- A matrix for the second case: one more entry `1` above the diagonal. -/
def J : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 0, 2, 0; 0, 0, 3]

/-- Let `A` be a real 3 by 3 matrix with characteristic polynomial `(t - 2)²(t - 3)`. Its minimal
polynomial is `(t - 2)(t - 3)` if `(A - 2I)(A - 3I) = 0`, and `(t - 2)²(t - 3)` otherwise. Both
cases occur. -/
theorem certificate :
    (∀ A : Matrix (Fin 3) (Fin 3) ℝ, A.charpoly = (X - C 2) ^ 2 * (X - C 3) →
      ((A - (2 : ℝ) • 1) * (A - (3 : ℝ) • 1) = 0 → minpoly ℝ A = (X - C 2) * (X - C 3)) ∧
      ((A - (2 : ℝ) • 1) * (A - (3 : ℝ) • 1) ≠ 0 →
        minpoly ℝ A = (X - C 2) ^ 2 * (X - C 3))) ∧
    (∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.charpoly = (X - C 2) ^ 2 * (X - C 3) ∧
      (A - (2 : ℝ) • 1) * (A - (3 : ℝ) • 1) = 0) ∧
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ, A.charpoly = (X - C 2) ^ 2 * (X - C 3) ∧
      (A - (2 : ℝ) • 1) * (A - (3 : ℝ) • 1) ≠ 0 := by
  refine ⟨fun A h => ⟨fun h0 => ?_, fun h0 => ?_⟩, ⟨D, ?_, ?_⟩, ⟨J, ?_, fun h0 => ?_⟩⟩
  · refine (candidates h).resolve_right fun hbig => ?_
    have hd : minpoly ℝ A ∣ (X - C 2) * (X - C 3) :=
      minpoly.dvd ℝ A ((aeval_short A).trans h0)
    have hle := natDegree_le_of_dvd hd (((monic_X_sub_C 2).mul (monic_X_sub_C 3)).ne_zero)
    rw [hbig, ((monic_X_sub_C (2 : ℝ)).pow 2).natDegree_mul (monic_X_sub_C 3),
      (monic_X_sub_C (2 : ℝ)).natDegree_mul (monic_X_sub_C 3), natDegree_pow, natDegree_X_sub_C,
      natDegree_X_sub_C] at hle
    omega
  · refine (candidates h).resolve_left fun hsmall => h0 ?_
    rw [← aeval_short, ← hsmall, minpoly.aeval]
  · rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [D, pow_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_three]
  · rw [Matrix.charpoly, Matrix.det_fin_three]
    simp [J, pow_two]
  · have h1 := congrFun (congrFun h0 0) 1
    norm_num [J, Matrix.mul_apply, Fin.sum_univ_three] at h1

end Arche.Developments.FourZeros.Claim3

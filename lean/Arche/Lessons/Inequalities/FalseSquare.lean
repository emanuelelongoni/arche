import Mathlib
noncomputable section
open Matrix Finset
open scoped MatrixOrder ComplexOrder
namespace Arche.Lessons.Inequalities.FalseSquare
open Polynomial
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def A : M := !![1,1;1,1]
def B : M := !![2,1;1,1]

/-- lin.inequalities.false-square.witness -/
theorem witness : 0 ≤ A ∧ A ≤ B ∧ ¬ A^2 ≤ B^2 := by
  have ha : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have cp : A.charpoly = X*(X-C 2) := by
    rw [charpoly_fin_two]
    simp [A, trace, Fin.sum_univ_two, det_fin_two]
    rw [map_ofNat]
    ring
  have pa : A.PosSemidef := by
    apply ha.posSemidef_iff_eigenvalues_nonneg.mpr
    intro i
    have e := congrArg (Polynomial.eval (ha.eigenvalues i : ℂ)) cp
    rw [ha.charpoly_eq, eval_prod, prod_eq_zero (mem_univ i) (by simp)] at e
    simp at e
    rcases e with h|h
    · exact le_of_eq h.symm
    · have h' := congrArg Complex.re (sub_eq_zero.mp h)
      norm_num at h'
      rw [h']; norm_num
  have d : B-A = diagonal ![1,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,B,diagonal]
  refine ⟨pa.nonneg, le_iff.mpr (d.symm ▸ PosSemidef.diagonal (by intro i; fin_cases i <;> simp)), ?_⟩
  have squares : B^2-A^2 = (!![3,1;1,0] : M) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,B,pow_two,Matrix.mul_apply,Fin.sum_univ_two]
  have neg : (B^2-A^2).det = -1 := by rw [squares]; norm_num [det_fin_two]
  have herm : (B^2-A^2).IsHermitian := by
    rw [squares]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have negative : ∃ i, herm.eigenvalues i < 0 := by
    by_contra! h
    have bad := (herm.posSemidef_iff_eigenvalues_nonneg.mpr h).det_nonneg
    rw [neg] at bad
    exact (by norm_num : ¬ (0 : ℝ) ≤ (-1 : ℂ).re) bad.1
  obtain ⟨i,hi⟩ := negative
  exact fun h => hi.not_ge (herm.posSemidef_iff_eigenvalues_nonneg.mp (le_iff.mp h) i)
end Arche.Lessons.Inequalities.FalseSquare


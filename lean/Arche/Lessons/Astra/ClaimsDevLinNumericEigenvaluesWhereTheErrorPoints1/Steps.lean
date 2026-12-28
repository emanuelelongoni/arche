import Arche.Lessons.MissingAlgebra.Linear.QR

namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.Steps

open Matrix Arche.Lessons.MissingAlgebra.Linear.QR Arche.Lessons.MissingAlgebra.Linear.QRFactors
noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
def m (a b c d : ℝ) : Mat := !![↑a, ↑b; ↑c, ↑d]
def symm (a b d : ℝ) : Mat := m a b b d

/-- Normalize the first column, then take its positive quarter turn for the second. -/
lemma next {M : Mat} {A Q R : ℕ → Mat} (h : Iteration M A Q R) (k : ℕ)
    (a b d : ℝ) (ha : 0 < a) (hd : 0 < a*d-b^2) (hk : A k = symm a b d) :
    A (k+1) = symm (a+b^2*(a+d)/(a^2+b^2)) (b*(a*d-b^2)/(a^2+b^2))
      (a*(a*d-b^2)/(a^2+b^2)) := by
  let s := Real.sqrt (a^2+b^2)
  have hs : 0 < s := by unfold s; positivity
  have sqs : s^2 = a^2+b^2 := Real.sq_sqrt (by positivity)
  have sqc : (s : ℂ)^2 = (a : ℂ)^2 + (b : ℂ)^2 := by exact_mod_cast sqs
  let U := m (a/s) (-b/s) (b/s) (a/s)
  let V := m s (b*(a+d)/s) 0 ((a*d-b^2)/s)
  have hu : Unit' U := by
    unfold Unit'
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [U, m, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> simp only [sqc] <;> ring
  have hv : Pos V := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact False.elim (by revert hij; decide) | simp [V,m]
    · intro i
      fin_cases i
      · exact ⟨hs, rfl⟩
      · exact ⟨div_pos hd hs, rfl⟩
  have uv : U * V = symm a b d := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      simp [U,V,symm,m,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> simp only [sqc] <;> ring
  obtain ⟨q,r⟩ := unique (h.unit k) hu (h.pos k) hv ((h.split k).symm.trans (hk.trans uv.symm))
  rw [h.next, q, r]
  have hn : (a : ℂ)^2 + (b : ℂ)^2 ≠ 0 := by exact_mod_cast (show a^2+b^2 ≠ 0 by positivity)
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [U,V,symm,m,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp [hn] <;> simp only [sqc] <;> ring

theorem example_steps :
    (∃ A Q R, Iteration (symm 2 1 2) A Q R) ∧
    ∀ A Q R, Iteration (symm 2 1 2) A Q R →
      A 1 = symm (14/5) (3/5) (6/5) ∧
      A 2 = symm (122/41) (9/41) (42/41) ∧
      A 3 = symm (1094/365) (27/365) (366/365) := by
  refine ⟨exists_iteration ?_, fun A Q R h => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    norm_num [Matrix.det_fin_two, symm, m]
  · have h1 := next h 0 2 1 2 (by norm_num) (by norm_num) h.start
    norm_num at h1
    have h2 := next h 1 (14/5) (3/5) (6/5) (by norm_num) (by norm_num) h1
    norm_num at h2
    have h3 := next h 2 (122/41) (9/41) (42/41) (by norm_num) (by norm_num) h2
    norm_num at h3
    exact ⟨h1,h2,h3⟩

def D := symm 1 0 2

theorem diagonal :
    (∃ A Q R, Iteration D A Q R) ∧
    ∀ A Q R, Iteration D A Q R → ∀ k : ℕ, A k = D := by
  refine ⟨exists_iteration ?_, fun A Q R h k => ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    norm_num [Matrix.det_fin_two, D, symm, m]
  · induction k with
    | zero => exact h.start
    | succ k ih =>
      simpa [D] using next h k 1 0 2 (by norm_num) (by norm_num) ih

end
end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints1.Steps

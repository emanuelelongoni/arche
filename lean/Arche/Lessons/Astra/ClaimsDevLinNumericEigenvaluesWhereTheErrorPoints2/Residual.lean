import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints2.Residual

open Matrix
open scoped RealInnerProductSpace
variable {n : ℕ}

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def eigen (A : M n) (r : ℝ) := ∃ v : V n, v ≠ 0 ∧ A.toEuclideanLin v = r • v

lemma near (A : M n) (hA : A.IsHermitian) (μ : ℝ) (y : V n) (hy : ‖y‖ = 1)
    (small : ‖A.toEuclideanLin y - μ • y‖ ≤ 0.01) :
    ∃ r, eigen A r ∧ |r - μ| ≤ 0.01 := by
  let b := hA.eigenvectorBasis
  let l := hA.eigenvalues
  have eigenvec (i) : A.toEuclideanLin (b i) = l i • b i := by
    ext j
    exact congrFun (hA.mulVec_eigenvectorBasis i) j
  have u := b.sum_sq_norm_inner_right y
  rw [hy,one_pow] at u
  have : Nonempty (Fin n) := by
    by_contra! h
    simp at u
  obtain ⟨i,hi⟩ := Finite.exists_min (fun i => |l i - μ|)
  refine ⟨l i,⟨b i,fun h => by have := b.norm_eq_one i; simp [h] at this,eigenvec i⟩,?_⟩
  apply le_of_sq_le_sq _ (by norm_num)
  calc
    |l i - μ|^2 = |l i - μ|^2 * ∑ j, ‖⟪b j, y⟫‖^2 := by rw [u,mul_one]
    _ ≤ ‖A.toEuclideanLin y - μ • y‖^2 := by
      rw [Finset.mul_sum,← b.sum_sq_norm_inner_right]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [inner_sub_right,← (isSymmetric_toEuclideanLin_iff.mpr hA) (b j) y,
        eigenvec,real_inner_smul_left,real_inner_smul_right,← sub_mul,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hi j) _) (sq_nonneg _)
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) small _

noncomputable def D : M 2 := diagonal ![1,1.01]
noncomputable def y₀ : V 2 := WithLp.toLp 2 ![0.6,0.8]
noncomputable def y₁ : V 2 := WithLp.toLp 2 ![1,0]

lemma axes (v : V 2) (r : ℝ) (hv : D.toEuclideanLin v = r • v) :
    (1-r)*v 0 = 0 ∧ (1.01-r)*v 1 = 0 := by
  have eq (i : Fin 2) : ![(1:ℝ),1.01] i * v i = r * v i := by
    rw [← mulVec_diagonal]
    exact congrArg (fun w : V 2 => w i) hv
  constructor
  · rw [sub_mul,sub_eq_zero]; exact eq 0
  · rw [sub_mul,sub_eq_zero]; exact eq 1

theorem small_residual :
    (∀ (A : M n), A.IsHermitian → ∀ (μ : ℝ) (y : V n), ‖y‖ = 1 →
      ‖A.toEuclideanLin y - μ • y‖ ≤ 0.01 → ∃ r, eigen A r ∧ |r - μ| ≤ 0.01) ∧
    D.IsHermitian ∧ ‖y₀‖ = 1 ∧ ‖D.toEuclideanLin y₀ - (1:ℝ) • y₀‖ ≤ 0.01 ∧
    (∀ (v : V 2) (r : ℝ), D.toEuclideanLin v = r • v → 0.01 < ‖v-y₀‖) ∧
    ‖y₁‖ = 1 ∧ ‖D.toEuclideanLin y₁ - (0.999:ℝ) • y₁‖ ≤ 0.01 ∧
    IsGreatest {r | eigen D r} 1.01 ∧ (0.01:ℝ) < |1.01-0.999| := by
  refine ⟨near,?_,?_,?_,?_,?_,?_,⟨?_,?_⟩,by norm_num⟩
  · simp [D,IsHermitian]
  · norm_num [y₀,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  · apply le_of_sq_le_sq _ (by norm_num)
    norm_num [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,D,y₀,toLpLin_apply,mulVec_diagonal]
  · intro v r hv
    obtain ⟨a,b⟩ := axes v r hv
    have hz : v 0 = 0 ∨ v 1 = 0 := by
      rcases mul_eq_zero.mp a with h|h <;> rcases mul_eq_zero.mp b with l|l <;> first | tauto | linarith
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    rcases hz with h|h <;> norm_num [h,y₀] <;> nlinarith
  · norm_num [y₁,EuclideanSpace.norm_eq,Fin.sum_univ_two]
  · apply le_of_sq_le_sq _ (by norm_num)
    norm_num [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,D,y₁,toLpLin_apply,mulVec_diagonal]
  · refine ⟨WithLp.toLp 2 ![0,1],?_,?_⟩
    · intro he
      have := congrArg (fun w : V 2 => w 1) he
      norm_num at this
    · ext i
      fin_cases i <;> norm_num [D,toLpLin_apply,mulVec_diagonal]
  · rintro r ⟨v,hv,he⟩
    obtain ⟨a,b⟩ := axes v r he
    by_contra! h
    have u := (mul_eq_zero.mp a).resolve_left (by linarith)
    have w := (mul_eq_zero.mp b).resolve_left (by linarith)
    exact hv (by ext i; fin_cases i <;> simp [u,w])

end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints2.Residual

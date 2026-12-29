import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints2.QR
open Matrix Submodule

abbrev Mat (n : ℕ) (K : Type*) := Matrix (Fin n) (Fin n) K

theorem one_factorisation :
    let A : Mat 2 ℝ := !![3,4;4,12]
    let Q : Mat 2 ℝ := !![3/5,-4/5;4/5,3/5]
    let R : Mat 2 ℝ := !![5,12;0,4]
    Real.sqrt (A 0 0 ^ 2 + A 1 0 ^ 2) = 5 ∧
    Qᵀ*Q = 1 ∧ Q.det = 1 ∧ A = Q*R ∧ Qᵀ*A = R ∧
    A.det = 5*4 ∧ R*Q = Q⁻¹*A*Q ∧ A.trace = 15 ∧ (R*Q).trace = 15 ∧
    (∀ U : Mat 2 ℝ, ∀ r s t : ℝ, 0 < r → 0 < t → Uᵀ*U = 1 →
      A = U * !![r,s;0,t] → r = 5 ∧ s = 12 ∧ t = 4) := by
  intro A Q R
  have orth : Qᵀ*Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q,Matrix.mul_apply,Fin.sum_univ_two]
  have qr : Qᵀ*A = R := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Q,A,R,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨by norm_num [A, Real.sqrt_eq_iff_eq_sq],orth,by norm_num [Q,det_fin_two],?_,qr,by norm_num [A,det_fin_two],
    by rw [Matrix.inv_eq_left_inv orth,qr], by norm_num [A,trace,Fin.sum_univ_two],?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,Q,R,Matrix.mul_apply,Fin.sum_univ_two]
  · norm_num [R,Q,trace,Matrix.mul_apply,Fin.sum_univ_two]
  · intro U r s t hr ht hu he
    let V : Mat 2 ℝ := !![r,s;0,t]
    have h : Aᵀ*A = Vᵀ*V := by
      change A = U*V at he
      rw [he,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ U,hu,one_mul]
    have h₀ := congrArg (fun M : Mat 2 ℝ => M 0 0) h
    have h₁ := congrArg (fun M : Mat 2 ℝ => M 0 1) h
    have h₂ := congrArg (fun M : Mat 2 ℝ => M 1 1) h
    norm_num [V,A,Matrix.mul_apply,Fin.sum_univ_two] at h₀ h₁ h₂
    have er : r = 5 := by nlinarith
    have es : s = 12 := by rw [er] at h₁; linarith
    rw [es] at h₂
    exact ⟨er,es,by nlinarith⟩

theorem first_column :
    (∀ {K : Type*} [Field K] (n k : ℕ) (A Q R : Mat (n+1) K), IsUnit A →
      A^k = Q*R → (∀ i j, j < i → R i j = 0) →
      (A^k) *ᵥ Pi.single 0 1 = R 0 0 • Q.col 0 ∧ R 0 0 ≠ 0 ∧
      (K ∙ ((A^k) *ᵥ Pi.single 0 1)) = (K ∙ Q.col 0)) ∧
    (let A : Mat 3 ℝ := !![0,0,1;1,0,0;0,1,0]
     let Q := A
     let R : Mat 3 ℝ := 1
     IsUnit A ∧ A^1 = Q*R ∧ Qᵀ*Q = 1 ∧ (∀ i j, j < i → R i j = 0) ∧
     (∀ c : ℝ, A *ᵥ Q.col 0 ≠ c • Q.col 0) ∧
     (ℝ ∙ Q.col 0) ≠ (ℝ ∙ (A^1).row 0) ∧
     (ℝ ∙ Q.col 0) ≠ (ℝ ∙ ((A⁻¹)^1 *ᵥ Pi.single 0 1))) := by
  constructor
  · intro K _ n k A Q R hA hQR hR
    have he : (A^k) *ᵥ Pi.single 0 1 = R 0 0 • Q.col 0 := by
      rw [mulVec_single_one,hQR]
      ext i
      simp only [col_apply,Matrix.mul_apply,Pi.smul_apply,smul_eq_mul]
      rw [Finset.sum_eq_single 0, mul_comm]
      · intro j _ hj
        rw [hR j 0 (bot_lt_iff_ne_bot.mpr hj),mul_zero]
      · simp
    have hn : R 0 0 ≠ 0 := by
      intro hz
      rw [hz,zero_smul,← Matrix.mulVec_zero (A^k)] at he
      have hh := Matrix.mulVec_injective_of_isUnit (hA.pow k) he
      simpa using congrFun hh 0
    exact ⟨he,hn,by rw [he,span_singleton_smul_eq hn.isUnit]⟩
  · intro A Q R
    have orth : Aᵀ*A = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [A,Matrix.mul_apply,Fin.sum_univ_succ]
    refine ⟨(Matrix.isUnit_iff_isUnit_det A).mpr (Matrix.isUnit_det_of_left_inverse orth),
      by simp [Q,R],orth,fun i j hij => by simp [R,hij.ne'],?_,?_,?_⟩
    · intro c h
      have := congrFun h 2
      norm_num [Q,A,mulVec,dotProduct,Fin.sum_univ_succ] at this
    · intro h
      obtain ⟨c,hc⟩ := span_singleton_eq_span_singleton.mp h
      have := congrFun hc 2
      norm_num [Q,A] at this
    · rw [pow_one,Matrix.inv_eq_left_inv orth,mulVec_single_one]
      intro h
      obtain ⟨c,hc⟩ := span_singleton_eq_span_singleton.mp h
      have := congrFun hc 2
      norm_num [Q,A] at this

end Arche.Lessons.Astra.ClaimsDevLinNumericEigenvaluesWhereTheErrorPoints2.QR

import Arche.Lessons.Next.C4Numeric.Nearby

namespace Arche.Lessons.Astra.ClaimsDevLinNumericConditionWhoseFault2.Data
open Matrix Arche.Lessons.Next.C4Numeric.Nearby
open scoped Matrix.Norms.L2Operator
noncomputable section

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev V := EuclideanSpace ℝ (Fin 2)
def D (a b : ℝ) : Mat := !![a,0;0,b]

lemma length (s t : ℝ) : ‖(!₂[s,t] : V)‖ = Real.sqrt (s^2+t^2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

lemma diagNorm (a b : ℝ) : ‖D a b‖ = max |a| |b| := by
  let m := max |a| |b|
  apply le_antisymm
  · refine Arche.Lessons.Next.C4Numeric.Nearby.norm_le _ (by positivity) fun x => ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, act_apply, D, mul_pow, mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg a) (show |a| ≤ m from le_max_left _ _) 2) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg b) (show |b| ≤ m from le_max_right _ _) 2) (sq_nonneg _))
  · have h (s t : ℝ) : act (D a b) !₂[s,t] = !₂[a*s,b*t] := by
      ext i
      fin_cases i <;> simp [act_apply, Fin.sum_univ_two,D]
    apply max_le
    · simpa [h,length, Real.sqrt_sq_eq_abs] using act_le (D a b) !₂[1,0]
    · simpa [h,length, Real.sqrt_sq_eq_abs] using act_le (D a b) !₂[0,1]

theorem calculate_backward :
    let A := D 1 2
    let b : V := !₂[3,4]
    let y : V := !₂[4,3]
    let r := b - act A y
    r = !₂[-1,-2] ∧ |r 0| = 1 ∧ |r 1| = 2 ∧ ‖r‖ = Real.sqrt 5 ∧
    ‖A‖ = 2 ∧ ‖b‖ = 5 ∧ ‖y‖ = 5 ∧ ‖A‖ * ‖y‖ + ‖b‖ = 15 ∧
    IsLeast (Allowed A b y) (Real.sqrt 5 / 15) ∧
    0.145 < Real.sqrt 5 / 15 ∧ Real.sqrt 5 / 15 < 0.155 := by
  intro A b y r
  have hr : r = !₂[-1,-2] := by
    ext i
    fin_cases i <;> norm_num [r,b,y,A,D,act_apply,Fin.sum_univ_two]
  have ha : ‖A‖ = 2 := by norm_num [A,diagNorm]
  have hn : ‖r‖ = Real.sqrt 5 := by rw [hr,length]; norm_num
  have hb : ‖b‖ = 5 := by norm_num [b,length,Real.sqrt_eq_iff_mul_self_eq]
  have hy : ‖y‖ = 5 := by norm_num [y,length,Real.sqrt_eq_iff_mul_self_eq]
  have den : ‖A‖ * ‖y‖ + ‖b‖ = 15 := by rw [ha, hb, hy]; norm_num
  refine ⟨hr, by norm_num [hr], by norm_num [hr], hn, ha, hb, hy, den, ?_, ?_, ?_⟩
  · rw [← hn, ← den]
    exact residual A (norm_ne_zero_iff.mp (by rw [hb]; norm_num)) y
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

theorem smallest_change :
    let A := D 100 4
    let E := D 0 (-4)
    A.det = 400 ∧ IsUnit A ∧ ‖A‖ = 100 ∧ ‖A‖ * ‖A⁻¹‖ = 25 ∧
    ¬ IsUnit (A + E) ∧ ‖E‖ = 4 ∧ ‖E‖ / ‖A‖ = 1/25 ∧
    IsLeast {t : ℝ | ∃ B : Mat, ¬ IsUnit (A+B) ∧ t = ‖B‖} 4 := by
  intro A E
  have det : A.det = 400 := by norm_num [A,D,det_fin_two]
  have u : IsUnit A := by rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero,det]; norm_num
  have ha : ‖A‖ = 100 := by norm_num [A,diagNorm]
  have hi : A⁻¹ = D (1/100) (1/4) := by
    apply inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,D,mul_apply,Fin.sum_univ_two,one_apply]
  have k : ‖A‖ * ‖A⁻¹‖ = 25 := by rw [ha,hi,diagNorm]; norm_num
  have he : ¬ IsUnit (A + E) := by
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    norm_num [A,E,D,det_fin_two]
  have ne : ‖E‖ = 4 := by norm_num [E,diagNorm]
  refine ⟨det,u,ha,k,he,ne,by rw [ne,ha]; norm_num, ⟨E,he,ne.symm⟩, ?_⟩
  rintro t ⟨B,h,rfl⟩
  by_contra! lt
  exact h (step1 (ε := ‖B‖ / 100) u (by rw [ha]; linarith) (by rw [k]; linarith))

end
end Arche.Lessons.Astra.ClaimsDevLinNumericConditionWhoseFault2.Data

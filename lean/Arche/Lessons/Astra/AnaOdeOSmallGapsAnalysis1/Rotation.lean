import Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Global

namespace Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Rotation
noncomputable section

open Set Function Filter Metric Real
open scoped Topology
open Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1 Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Shared
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1
open Complex (I)

open Global

lemma plus_val (M N : Mat) (v : ℂ) : (M+N) v = M v + N v := rfl
lemma scale_val (a : ℝ) (M : Mat) (v : ℂ) : (a • M) v = a • M v := rfl
lemma left_scale (M N : Mat) (r : ℝ) : (r • M) * N = r • (M * N) := rfl
lemma right_scale (M N : Mat) (r : ℝ) : M * (r • N) = r • (M * N) :=
  ContinuousLinearMap.ext fun v => map_smul M r (N v)

lemma B_op (z : ℂ) : ‖B z‖ = |z.re| := by simp

lemma A_difference (r s : ℝ) : A r - A s = (r-s) • B := by unfold A;rw [sub_smul r s B];abel

lemma law_near {a b : ℝ} : ‖A a - A b‖ ≤ |a-b| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro z
  rw [A_difference,scale_val,norm_smul,Real.norm_eq_abs,B_op]
  exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)

lemma first (t : ℝ) (z : ℂ) : (R t z).re = cos t*z.re+sin t*z.im := by
  unfold R
  simp only [plus_val,scale_val,unit_apply,
    Complex.add_re,Complex.smul_re,A_re,smul_eq_mul]

lemma second (t : ℝ) (z : ℂ) : (R t z).im = cos t*z.im-sin t*z.re := by
  unfold R
  simp only [plus_val,scale_val,unit_apply,
    Complex.add_im,Complex.smul_im,A_im,smul_eq_mul]
  ring

lemma isometry (t : ℝ) (z : ℂ) : ‖R t z‖ = ‖z‖ := by
  have h : ‖R t z‖ ^ 2 = ‖z‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,first,second]
    linear_combination (z.re^2+z.im^2) * Real.cos_sq_add_sin_sq t
  nlinarith [norm_nonneg (R t z),norm_nonneg z]

lemma inverse (t : ℝ) : R (-t)*R t = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  rw [mat_apply,unit_apply]
  apply Complex.ext
  · rw [first,first,second,cos_neg,sin_neg]
    linear_combination z.re * Real.cos_sq_add_sin_sq t
  · rw [second,first,second,cos_neg,sin_neg]
    linear_combination z.im * Real.cos_sq_add_sin_sq t

lemma inverse' (t : ℝ) : R t*R (-t) = 1 := by simpa using inverse (-t)

@[simp] lemma R_zero : R 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro z
  apply Complex.ext <;> simp [first,second]
@[simp] lemma R_pi : R π = -1 := by
  apply ContinuousLinearMap.ext
  intro z
  apply Complex.ext <;> simp [first,second]
lemma trace_rotation (t : ℝ) : trace (R t) = 2*cos t := by
  simp [trace,first,second]; ring

lemma square : A 1*A 1 = -1 := by
  apply ContinuousLinearMap.ext
  intro z
  apply Complex.ext <;> simp

lemma R_deriv (t : ℝ) : HasDerivAt R (A 1 * R t) t := by
  refine (((hasDerivAt_cos t).smul_const (1:Mat)).add
    ((hasDerivAt_sin t).smul_const (A 1))).congr_deriv ?_
  rw [R,mul_add,right_scale,mul_one,right_scale,square,smul_neg,neg_smul,add_comm]

lemma R_deriv_inv (t : ℝ) : HasDerivAt (fun s => R (-s)) (-(R (-t) * A 1)) t := by
  have h := (R_deriv (-t)).scomp (h := fun s : ℝ => -s) t (hasDerivAt_neg t)
  rw [neg_smul,one_smul] at h
  refine h.congr_deriv ?_
  rw [R,mul_add,add_mul,right_scale,right_scale,left_scale,left_scale,mul_one,one_mul]

lemma unperturbed : MatrixSolution (law (fun _ => 1)) R := ⟨R_zero,R_deriv⟩

lemma N_norm (t : ℝ) : ‖N t‖ = 1 := by
  have e (z : ℂ) : ‖N t z‖ = |(R t z).re| := by
    rw [N,mat_apply,mat_apply,isometry,B_op]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [e,one_mul,← isometry t z]
    exact Complex.abs_re_le_norm _
  · have l := (N t).le_opNorm (R (-t) 1)
    rw [e,← mat_apply,inverse',isometry] at l
    simpa using l

lemma K_le (t : ℝ) : ‖K t‖ ≤ 1 := by
  rw [K,norm_smul,N_norm,mul_one,Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

lemma periodic (ε : ℝ) : Periodic (pump ε) π := by
  intro t
  unfold pump
  rw [mul_add,Real.cos_add_two_pi]

end
end Arche.Lessons.Astra.AnaOdeOSmallGapsAnalysis1.Rotation

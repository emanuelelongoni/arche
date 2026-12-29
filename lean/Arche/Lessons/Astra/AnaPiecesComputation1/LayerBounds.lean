import Mathlib
namespace Arche.Lessons.Astra.AnaPiecesComputation1.LayerBounds
open MeasureTheory Set
noncomputable section

abbrev μ := volume.restrict (Ioc (0:ℝ) 1)

structure Hzero (u : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval u 0 1
  left : u 0 = 0
  right : u 1 = 0
  finite : MemLp (deriv u) 2 μ

def slopeNorm (u : ℝ → ℝ) := Real.sqrt (∫ x, deriv u x ^ 2 ∂μ)
def form (ε : ℝ) (u v : ℝ → ℝ) :=
  ∫ x, ε * (deriv u x * deriv v x) + deriv u x * v x ∂μ

variable {u v : ℝ → ℝ}

lemma cauchy {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) (f := f) (g := g)
    Real.HolderConjugate.two_two (by simpa using hf) (by simpa using hg)
  simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs,Real.sqrt_eq_rpow] using h

lemma normBound (hu : Hzero u) : (∫ x, ‖deriv u x‖ ∂μ) ≤ slopeNorm u := by
  have h := cauchy hu.finite (memLp_const (μ := μ) (1:ℝ))
  simpa [slopeNorm,μ,Real.volume_Ioc] using h

lemma pointwise (hu : Hzero u) (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
    ‖u x‖ ≤ slopeNorm u := by
  have h : AbsolutelyContinuousOnInterval u 0 x := hu.ac.mono (by
    rw [uIcc_of_le hx.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl hx.2)
  have e := h.integral_deriv_eq_sub
  rw [hu.left,sub_zero] at e
  rw [← e]
  refine (intervalIntegral.norm_integral_le_integral_norm hx.1.le).trans ?_
  refine (intervalIntegral.integral_mono_interval le_rfl hx.1.le hx.2
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) hu.ac.intervalIntegrable_deriv.norm).trans ?_
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact normBound hu

lemma transport (hu : Hzero u) (hv : Hzero v) : Integrable (fun x => deriv u x * v x) μ :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (hu.ac.intervalIntegrable_deriv.mul_continuousOn hv.ac.continuousOn)

lemma split (ε : ℝ) (hu : Hzero u) (hv : Hzero v) :
    form ε u v = ε * (∫ x, deriv u x * deriv v x ∂μ) + ∫ x, deriv u x * v x ∂μ := by
  have h : Integrable (fun x => deriv u x * deriv v x) μ := hu.finite.integrable_mul hv.finite
  rw [form, integral_add (h.const_mul ε) (transport hu hv),integral_const_mul]

theorem bounds (ε : ℝ) (he : 0 < ε) (u v : ℝ → ℝ) (hu : Hzero u) (hv : Hzero v) :
    ε * slopeNorm u ^ 2 = form ε u u ∧ |form ε u v| ≤ (1+ε) * slopeNorm u * slopeNorm v := by
  constructor
  · have h := hu.ac.integral_mul_deriv_eq_deriv_mul hu.ac
    rw [hu.left,hu.right,intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one] at h
    simp_rw [mul_comm (u _) (deriv u _)] at h
    have ht : (∫ x, deriv u x * u x ∂μ) = 0 := by unfold μ; linarith
    rw [split ε hu hu,ht,add_zero,slopeNorm,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    simp [sq]
  · have hd : |∫ x, deriv u x * deriv v x ∂μ| ≤ slopeNorm u * slopeNorm v := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      simp_rw [norm_mul]
      exact cauchy hu.finite hv.finite
    have ht : |∫ x, deriv u x * v x ∂μ| ≤ slopeNorm u * slopeNorm v := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hi : Integrable (fun x => ‖deriv u x‖) μ :=
        (hu.finite.integrable (by norm_num)).norm
      refine (integral_mono_ae (transport hu hv).norm (hi.mul_const (slopeNorm v)) ?_).trans ?_
      · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with x hx
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (pointwise hv x hx) (norm_nonneg _)
      · rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (normBound hu) (Real.sqrt_nonneg _)
    rw [split ε hu hv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos he]
    linarith [mul_le_mul_of_nonneg_left hd he.le]

end
end Arche.Lessons.Astra.AnaPiecesComputation1.LayerBounds

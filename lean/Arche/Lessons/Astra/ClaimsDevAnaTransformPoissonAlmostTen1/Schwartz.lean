import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen1.Schwartz

open MeasureTheory Filter Topology FourierTransform
open scoped SchwartzMap
noncomputable section

def scale {h : ℝ} (hh : 0 < h) : ℝ ≃L[ℝ] ℝ where
  toFun x := h * x
  invFun x := x/h
  map_add' x y := mul_add h x y
  map_smul' c x := mul_left_comm _ _ _
  left_inv x := mul_div_cancel_left₀ x hh.ne'
  right_inv x := mul_div_cancel₀ _ hh.ne'
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def dilate (f : 𝓢(ℝ, ℂ)) {h : ℝ} (hh : 0 < h) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scale hh) f

lemma transform (f : 𝓢(ℝ, ℂ)) {h : ℝ} (hh : 0 < h) (k : ℝ) :
    (h : ℂ) * (𝓕 (dilate f hh)) k = (𝓕 f) (k/h) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq', Real.fourier_eq']
  let g (x : ℝ) := Complex.exp (↑(-2 * Real.pi * inner ℝ x (k/h)) * Complex.I) • f x
  have he (x : ℝ) : inner ℝ (h*x) (k/h) = inner ℝ x k := by
    simp only [Real.inner_apply]
    field_simp
  have eq (x : ℝ) : Complex.exp (↑(-2 * Real.pi * inner ℝ x k) * Complex.I) • dilate f hh x =
      g (h*x) := by
    unfold g
    rw [he]
    rfl
  simp_rw [eq]
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hh), ← Complex.real_smul,
    smul_inv_smul₀ hh.ne']

lemma samples (f : 𝓢(ℝ, ℂ)) : Summable (fun n : ℤ => f n) :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

lemma poisson (f : 𝓢(ℝ, ℂ)) {h : ℝ} (hh : 0 < h) :
    Summable (fun n : ℤ => f (h*n)) ∧ Summable (fun k : ℤ => (𝓕 f) (k/h)) ∧
    (h : ℂ) * ∑' n : ℤ, f (h*n) = ∑' k : ℤ, (𝓕 f) (k/h) := by
  have he : ∑' n : ℤ, dilate f hh n = ∑' n : ℤ, (𝓕 (dilate f hh)) n := by
    simpa using (dilate f hh).tsum_eq_tsum_fourier 0
  refine ⟨samples (dilate f hh),?_,?_⟩
  · simp_rw [← transform f hh]
    exact (samples (𝓕 (dilate f hh))).mul_left _
  · simp_rw [← transform f hh,tsum_mul_left,← he]
    rfl

lemma integral (f : 𝓢(ℝ, ℂ)) : (𝓕 f) 0 = ∫ x, f x := by
  simp [SchwartzMap.fourier_coe,Real.fourier_eq']

/-- Remove the zero frequency. Each remaining term is bounded by the
Schwartz seminorm times h^p / |k|^p. -/
lemma error (f : 𝓢(ℝ, ℂ)) {h : ℝ} (hh : 0 < h) {p : ℕ} (hp : 1 < p) :
    ‖(h : ℂ) * (∑' n : ℤ, f (h*n)) - ∫ x, f x‖ ≤
      SchwartzMap.seminorm ℝ p 0 (𝓕 f) * h^p * ∑' k : ℤ, 1 / |(k:ℝ)|^p := by
  let C := SchwartzMap.seminorm ℝ p 0 (𝓕 f)
  let r (k : ℤ) := (𝓕 f) (k/h) - if k = 0 then (𝓕 f) 0 else 0
  have H := (poisson f hh).2.1.hasSum.sub (hasSum_ite_eq (0:ℤ) ((𝓕 f) 0))
  have hs : HasSum r ((h : ℂ) * (∑' n : ℤ, f (h*n)) - ∫ x, f x) := by
    rw [(poisson f hh).2.2,← integral]
    exact H
  have d : Summable (fun k : ℤ => 1 / |(k:ℝ)|^p) := by
    simpa only [Real.norm_eq_abs,abs_div,abs_one,abs_pow] using
      (Real.summable_one_div_int_pow.mpr hp).norm
  have b (k : ℤ) : ‖r k‖ ≤ C*h^p * (1 / |(k:ℝ)|^p) := by
    by_cases hk : k = 0
    · simp [r,hk,zero_pow (show p ≠ 0 by omega)]
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hh' : |(k : ℝ) / h| ^ p * ‖(𝓕 f) (k/h)‖ ≤ C :=
      SchwartzMap.norm_pow_mul_le_seminorm ℝ (𝓕 f) p _
    simp only [r,ite_eq_right hk,sub_zero]
    rw [abs_div,abs_of_pos hh,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hh'
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact hh'
  rw [← hs.tsum_eq,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hs.summable.norm).trans
    (hs.summable.norm.tsum_le_tsum b (d.mul_left _))

theorem certificate (f : 𝓢(ℝ, ℂ)) :
    (∀ h : ℝ, 0 < h →
      Summable (fun n : ℤ => f (h*n)) ∧ Summable (fun k : ℤ => (𝓕 f) (k/h)) ∧
      (h : ℂ) * ∑' n : ℤ, f (h*n) = ∑' k : ℤ, (𝓕 f) (k/h)) ∧
    ∀ N : ℕ, Tendsto (fun h : ℝ =>
      ((h : ℂ) * (∑' n : ℤ, f (h*n)) - ∫ x, f x) / (h : ℂ)^N)
      (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun _ hh => poisson f hh,fun N => ?_⟩
  let M := SchwartzMap.seminorm ℝ (N+2) 0 (𝓕 f)
  let Z := ∑' k : ℤ, 1 / |(k:ℝ)|^(N+2)
  have hc : Tendsto (fun h : ℝ => M*h^2*Z) (𝓝[>] 0) (𝓝 0) := by
    have ct : Continuous (fun h : ℝ => M*h^2*Z) := by fun_prop
    simpa only [zero_pow (by decide : 2 ≠ (0:ℕ)),mul_zero,zero_mul] using
      ((ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hc
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh,
    div_le_iff₀ (by positivity)]
  exact (error f hh (show 1 < N+2 by omega)).trans_eq (by unfold M Z; ring)

end
end Arche.Lessons.Astra.ClaimsDevAnaTransformPoissonAlmostTen1.Schwartz

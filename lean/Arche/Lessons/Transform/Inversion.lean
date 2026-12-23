import Mathlib

open MeasureTheory Filter Real
open scoped FourierTransform SchwartzMap Real Topology ComplexConjugate

namespace Arche.Lessons.Transform.Inversion

open Complex (I)
noncomputable section

def G (t : ℝ) := Complex.exp (-π * (t : ℂ)^2)
def wave (x e t : ℝ) := (𝐞 (t*x) : ℂ) * G (e*t)

set_option maxHeartbeats 600000 in
lemma damped (f : 𝓢(ℝ, ℂ)) (x e : ℝ) (he : 0 < e) :
    (∫ t, wave x e t * 𝓕 f t) = ∫ y, G y * f (x + e*y) := by
  have expand : wave x e = fun t : ℝ =>
      Complex.exp (-π * ↑(e^2) * (t : ℂ)^2 + 2 * π * (I*x) * t) := by
    funext t
    rw [wave, G, Real.fourierChar_apply, ← Complex.exp_add]
    push_cast
    congr 1; ring
  have hi : Integrable (wave x e) := by
    rw [expand]
    simpa only [add_zero, neg_mul] using integrable_cexp_quadratic
      (b := π * ↑(e^2)) (by rw [Complex.re_ofReal_mul, Complex.ofReal_re]; exact mul_pos pi_pos (pow_pos he 2)) (2 * π * (I*x)) 0
  have transform (y : ℝ) : 𝓕 (wave x e) (x + e*y) = (e : ℂ)⁻¹ * G y := by
    have fixed : 𝓕 G = G := by
      have h := fourier_gaussian_pi (b := 1) (by simp)
      simp only [mul_one, Complex.one_cpow, div_one, one_mul] at h
      exact h
    have modulate : 𝓕 (wave x e) (x + e*y) = 𝓕 (fun t => G (e*t)) (e*y) := by
      rw [fourier_real_eq, fourier_real_eq]
      apply integral_congr_ae
      filter_upwards with t
      change 𝐞 (-(t * (x + e*y))) • (𝐞 (t*x) • G (e*t)) = _
      rw [smul_smul, ← AddChar.map_add_eq_mul, show -(t*(x + e*y))+t*x = -(t*(e*y)) by ring]
    have scale : 𝓕 (fun t => G (e*t)) (e*y) = e⁻¹ • 𝓕 G y := by
      rw [fourier_real_eq, fourier_real_eq, ← abs_of_pos (inv_pos.mpr he),
        ← Measure.integral_comp_mul_left]
      apply integral_congr_ae
      filter_upwards with t
      rw [show t*(e*y) = e*t*y by ring]
    rw [modulate, scale, fixed, Complex.real_smul, Complex.ofReal_inv]
  have exchange : (∫ t, wave x e t * 𝓕 f t) = ∫ t, 𝓕 (wave x e) t * f t := by
    change (∫ t, wave x e t • 𝓕 ⇑f t) = ∫ t, 𝓕 (wave x e) t • f t
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner hi f.integrable).symm
  rw [exchange, ← integral_add_left_eq_self _ x]
  have sub := Measure.integral_comp_mul_left
    (fun t => 𝓕 (wave x e) (x+t) * f (x+t)) e
  rw [abs_of_pos (inv_pos.mpr he), Complex.real_smul, Complex.ofReal_inv] at sub
  apply mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr he.ne'))
  rw [← sub, ← integral_const_mul]
  simp only [transform, mul_assoc]

lemma pointwise (f : 𝓢(ℝ, ℂ)) (x : ℝ) : 𝓕⁻ (𝓕 ⇑f) x = f x := by
  have left : Tendsto (fun e => ∫ t, wave x e t * 𝓕 f t) (𝓝[>] (0 : ℝ))
      (𝓝 (𝓕⁻ (𝓕 ⇑f) x)) := by
    rw [fourierInv_eq_fourier_neg, fourier_real_eq]
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖𝓕 f t‖)
    · filter_upwards with e
      exact Continuous.aestronglyMeasurable (by unfold wave G; fun_prop)
    · filter_upwards with e
      filter_upwards with t
      have bound : ‖G (e*t)‖ ≤ 1 := by
        rw [G, Complex.norm_exp, Real.exp_le_one_iff]
        simp [pow_two, Complex.mul_re]
        nlinarith [mul_nonneg pi_pos.le (sq_nonneg (e*t))]
      simpa [wave, norm_mul] using mul_le_mul_of_nonneg_right bound (norm_nonneg (𝓕 f t))
    · exact (𝓕 f).integrable.norm
    · filter_upwards with t
      have h : Continuous (fun e => wave x e t * 𝓕 f t) := by unfold wave G; fun_prop
      simpa [ContinuousWithinAt, wave, G, Circle.smul_def] using! h.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have right : Tendsto (fun e => ∫ y, G y * f (x + e*y)) (𝓝[>] (0 : ℝ))
      (𝓝 (f x)) := by
    have hp : 0 < (π : ℂ).re := pi_pos
    have mass : (∫ y, G y) = 1 := by
      unfold G
      rw [integral_gaussian_complex hp, div_self (by exact_mod_cast Real.pi_ne_zero)]
      simp
    have limit : (∫ y, G y * f x) = f x := by rw [integral_mul_const, mass, one_mul]
    rw [← limit]
    apply tendsto_integral_filter_of_dominated_convergence
      (fun y => ‖G y‖ * SchwartzMap.seminorm ℝ 0 0 f)
    · filter_upwards with e
      exact Continuous.aestronglyMeasurable (by unfold G; fun_prop)
    · filter_upwards with e
      filter_upwards with y
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (f.norm_le_seminorm ℝ _) (norm_nonneg _)
    · exact (integrable_cexp_neg_mul_sq hp).norm.mul_const _
    · filter_upwards with y
      have h : Continuous (fun e => G y * f (x + e*y)) := by fun_prop
      simpa [ContinuousWithinAt] using h.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  exact tendsto_nhds_unique (left.congr' (eventually_mem_nhdsWithin.mono
    fun e he => damped f x e he)) right

/-- ana.transform.inversion.proof. Two transforms reflect, so the third is an inverse. -/
theorem inversion :
    (∀ (f : 𝓢(ℝ, ℂ)) (x : ℝ), f x = 𝓕⁻ (𝓕 ⇑f) x) ∧
    Function.Bijective (𝓕 : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ)) ∧
    ∀ f : 𝓢(ℝ, ℂ), 𝓕 (𝓕 (𝓕 (𝓕 f))) = f := by
  have reflect (f : 𝓢(ℝ, ℂ)) (x : ℝ) : 𝓕 (𝓕 f) x = f (-x) := by
    have h := pointwise f (-x)
    rw [fourierInv_eq_fourier_neg, neg_neg] at h
    exact h
  have fourth (f : 𝓢(ℝ, ℂ)) : 𝓕 (𝓕 (𝓕 (𝓕 f))) = f := by
    ext1 x
    rw [reflect, reflect, neg_neg]
  refine ⟨fun f x => (pointwise f x).symm, ⟨?_, fun f => ⟨_, fourth f⟩⟩, fourth⟩
  intro f g h
  calc
    f = 𝓕 (𝓕 (𝓕 (𝓕 f))) := (fourth f).symm
    _ = g := by rw [h, fourth]

end
end Arche.Lessons.Transform.Inversion

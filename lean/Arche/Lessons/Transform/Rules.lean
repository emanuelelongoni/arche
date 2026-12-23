import Mathlib

open MeasureTheory Filter Real
open scoped FourierTransform SchwartzMap Real Topology ComplexConjugate

namespace Arche.Lessons.Transform.Rules

noncomputable section
open Complex (I)
open scoped Convolution

def K (w x : ℝ) : ℂ := 𝐞 (-(x*w))

lemma kernel (w x : ℝ) : HasDerivAt (K w) (-2 * π * I * w * K w x) x := by
  have h := (Real.hasDerivAt_fourierChar (-(x*w))).scomp x
    (((hasDerivAt_id' x).mul_const w).neg)
  convert h using 1
  · rfl
  · simp [K, Complex.real_smul]; ring

set_option maxHeartbeats 500000 in
lemma parts (f : 𝓢(ℝ, ℂ)) (hd : Integrable (deriv ⇑f)) (w : ℝ) :
    𝓕 (deriv ⇑f) w = 2 * π * I * w * 𝓕 f w := by
  let c : ℂ := -2 * π * I * w
  have waveInt {g : ℝ → ℂ} (hg : Integrable g) : Integrable (K w * g) := by
    refine hg.norm.mono' ?_ ?_
    · exact (show Continuous (K w) by unfold K; fun_prop).aestronglyMeasurable.mul hg.1
    · filter_upwards with x
      simp [K]
  have bd : Tendsto (K w * ⇑f) (cocompact ℝ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [K, norm_mul] using f.tendsto_cocompact.norm
  have iv : Integrable ((fun x => c * K w x) * ⇑f) := by
    simpa only [Pi.mul_def, mul_assoc] using (waveInt f.integrable).const_mul c
  have ib := integral_mul_deriv_eq_deriv_mul
    (u := K w) (v := ⇑f) (u' := fun x => c * K w x) (v' := deriv ⇑f)
    (fun x _ => kernel w x) (fun x _ => f.hasDerivAt x) (waveInt hd) iv
    (bd.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_left))
    (bd.mono_left (by rw [cocompact_eq_atBot_atTop]; exact le_sup_right))
  have repr (g : ℝ → ℂ) : 𝓕 g w = ∫ x, K w x * g x := by
    simp only [fourier_real_eq, Circle.smul_def, smul_eq_mul, K]
  change 𝓕 (deriv ⇑f) w = 2 * π * I * w * 𝓕 ⇑f w
  rw [repr, repr]
  rw [ib]
  rw [sub_zero, zero_sub]
  simp_rw [mul_assoc c, integral_const_mul]
  simp [c]

lemma underIntegral (f : 𝓢(ℝ, ℂ)) (hx : Integrable fun x : ℝ => x • f x) (w : ℝ) :
    HasDerivAt (𝓕 ⇑f) (𝓕 (fun x : ℝ => -2 * π * I * x * f x) w) w := by
  let d (x : ℝ) := -2 * π * I * x * f x
  have hi : Integrable d := by
    simpa only [d, Complex.real_smul, mul_assoc] using hx.const_mul (-2 * π * I)
  have eq (g : ℝ → ℂ) : 𝓕 g = fun t => ∫ x, K t x * g x := by
    funext t; simp only [fourier_real_eq, Circle.smul_def, smul_eq_mul, K]
  rw [eq, eq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t x => K t x * f x)
    (F' := fun t x => K t x * d x) (bound := fun x => ‖d x‖) Filter.univ_mem ?_ ?_ ?_ ?_ hi.norm ?_).2
  · filter_upwards with t
    exact Continuous.aestronglyMeasurable (by unfold K; fun_prop)
  · refine f.integrable.norm.mono' (Continuous.aestronglyMeasurable (by unfold K; fun_prop)) ?_
    filter_upwards with x
    simp [K]
  · exact Continuous.aestronglyMeasurable (by unfold K d; fun_prop)
  · filter_upwards with x
    intro t _
    simp [K]
  · filter_upwards with x
    intro t _
    have h := (kernel x t).mul_const (f x)
    convert h using 1
    · funext y; simp [K, mul_comm]
    · unfold d K; rw [mul_comm x t]; ring

/-- ana.transform.rules.proof (a). The two operations and all Schwartz bounds. -/
theorem derivatives (f : 𝓢(ℝ, ℂ)) :
    𝓕 (deriv ⇑f) = (fun x : ℝ => 2 * π * I * x * 𝓕 f x) ∧
    deriv (𝓕 ⇑f) = 𝓕 (fun x : ℝ => -2 * π * I * x * f x) ∧
    ∃ g : 𝓢(ℝ, ℂ), ⇑g = 𝓕 ⇑f := by
  have hd : Integrable (deriv ⇑f) := (SchwartzMap.derivCLM ℝ ℂ f).integrable
  have ibp := funext (parts f hd)
  have hx : Integrable fun x : ℝ => x • f x := by
    rw [← SchwartzMap.smulLeftCLM_apply Function.HasTemperateGrowth.id' f]
    exact SchwartzMap.integrable _
  have under := underIntegral f hx
  have smooth : ContDiff ℝ (⊤ : ℕ∞) (𝓕 ⇑f) :=
    Real.contDiff_fourier (fun n _ => f.integrable_pow_mul volume n)
  refine ⟨ibp, funext fun w => (under w).deriv, ⟨𝓕 ⇑f, smooth, ?_⟩, rfl⟩
  intro k n
  exact ⟨_, fun x => Real.pow_mul_norm_iteratedFDeriv_fourier_le (f.smooth ⊤)
    (fun i j _ _ => f.integrable_pow_mul_iteratedFDeriv volume i j)
    (K := ⊤) (k := n) (n := k) le_top le_top x⟩

/-- ana.transform.rules.proof (b). Change variables in the defining integral. -/
theorem changes (f : ℝ → ℂ) (a e w : ℝ) (he : 0 < e) :
    𝓕 (fun x => f (x-a)) w = 𝐞 (-(a*w)) • 𝓕 f w ∧
    𝓕 (fun x => 𝐞 (a*x) • f x) w = 𝓕 f (w-a) ∧
    𝓕 (fun x => f (e*x)) w = e⁻¹ • 𝓕 f (w/e) := by
  simp only [fourier_real_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← integral_add_right_eq_self _ a, Circle.smul_def, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    rw [add_sub_cancel_right, add_mul, neg_add, add_comm, AddChar.map_add_eq_mul,
      Circle.smul_def, Circle.smul_def, Circle.coe_mul, mul_smul]
  · apply integral_congr_ae
    filter_upwards with x
    rw [smul_smul, ← AddChar.map_add_eq_mul, show -(x*w)+a*x = -(x*(w-a)) by ring]
  · rw [← abs_of_pos (inv_pos.mpr he), ← Measure.integral_comp_mul_left]
    apply integral_congr_ae
    filter_upwards with x
    rw [show e*x*(w/e) = x*w by field_simp]

def bell (x : ℝ) := Complex.exp (-π * (x : ℂ)^2)

lemma bellDiff (x : ℝ) : HasDerivAt bell (-2 * π * x * bell x) x := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using! Complex.ofRealCLM.hasDerivAt
  convert (((h.pow 2).const_mul (-(π : ℂ))).cexp) using 1
  · rfl
  · simp [bell]; ring

/-- ana.transform.rules.proof (c). Solve the transformed differential equation. -/
theorem gaussian : 𝓕 bell = bell := by
  have hp : 0 < (π : ℂ).re := Real.pi_pos
  have hi : Integrable bell := integrable_cexp_neg_mul_sq hp
  have hm : Integrable (fun x : ℝ => (x : ℂ) * bell x) := integrable_mul_cexp_neg_mul_sq hp
  have hd : deriv bell = fun x : ℝ => -2 * π * x * bell x :=
    funext fun x => (bellDiff x).deriv
  have hdi : Integrable (deriv bell) := by
    rw [hd]
    simpa only [mul_assoc] using hm.const_mul (-2 * (π : ℂ))
  have ibp := Real.fourier_deriv hi (fun x => (bellDiff x).differentiableAt) hdi
  have hx : Integrable (fun x : ℝ => x • bell x) := by
    simpa only [Complex.real_smul] using hm
  have ode (x : ℝ) : HasDerivAt (𝓕 bell) (-2 * π * x * 𝓕 bell x) x := by
    convert Real.hasDerivAt_fourier hi hx x using 1
    have eq : (fun y : ℝ => (-2 * π * I * y) • bell y) = I • deriv bell := by
      rw [hd]; ext1 y; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [eq]
    have lin : 𝓕 (I • deriv bell) x = I * 𝓕 (deriv bell) x := by
      simp only [fourier_real_eq, Circle.smul_def, Pi.smul_apply, smul_eq_mul,
        mul_left_comm _ I, integral_const_mul]
    simp only [lin, ibp, smul_eq_mul]
    linear_combination -2 * π * x * 𝓕 bell x * Complex.I_sq
  have zero (x : ℝ) : HasDerivAt (fun t => 𝓕 bell t / bell t) 0 x := by
    convert (ode x).div (bellDiff x) (Complex.exp_ne_zero _) using 1
    ring
  funext x
  have h := is_const_of_deriv_eq_zero (fun t => (zero t).differentiableAt)
    (fun t => (zero t).deriv) x 0
  have init : 𝓕 bell 0 = 1 := by
    simp only [fourier_real_eq, mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul, bell]
    rw [integral_gaussian_complex hp, div_self (by exact_mod_cast Real.pi_ne_zero)]
    simp
  rw [init, show bell 0 = 1 by simp [bell], one_div, inv_one] at h
  exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp h

lemma pairing {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕 f x * g x) = ∫ y, f y * 𝓕 g y := by
  have swap := VectorFourier.integral_fourierIntegral_swap (L := innerₗ ℝ)
    (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar continuous_inner hf hg
  simp only [ContinuousLinearMap.mul_apply', show ∀ x y : ℝ, innerₗ ℝ x y = inner ℝ x y from fun _ _ => rfl, Circle.smul_def, smul_eq_mul] at swap
  simp only [fourier_eq, Circle.smul_def, smul_eq_mul, ← integral_mul_const, ← integral_const_mul]
  refine Eq.trans ?_ (swap.trans ?_)
  · apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    ring
  · apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    rw [real_inner_comm]
    ring

/-- ana.transform.rules.proof (d). Fubini, translation and splitting the character. -/
theorem products {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕 f x * g x) = (∫ y, f y * 𝓕 g y) ∧
    (∀ᵐ x, Integrable fun y => f (x-y) * g y) ∧
    Integrable (fun x => ∫ y, f (x-y) * g y) ∧
    ∀ w, 𝓕 (fun x => ∫ y, f (x-y) * g y) w = 𝓕 f w * 𝓕 g w := by
  let B := (ContinuousLinearMap.mul ℂ ℂ).flip
  refine ⟨pairing hf hg, hg.ae_convolution_exists B hf, hg.integrable_convolution B hf, ?_⟩
  intro w
  change 𝓕 (g ⋆[B] f) w = _
  rw [Real.fourier_bilin_convolution_eq_integral B hg hf, fourier_eq, fourier_eq,
    ← integral_mul_const]
  congr 1
  funext y
  rw [← integral_const_mul]
  congr 1
  funext x
  rw [inner_add_left, neg_add, AddChar.map_add_eq_mul]
  simp [B, Circle.smul_def]
  ring

/-- ana.transform.rules.proof. All four rules in the order of the proof. -/
theorem rules :
    (∀ (f : 𝓢(ℝ, ℂ)),
      𝓕 (deriv ⇑f) = (fun x : ℝ => 2 * π * I * x * 𝓕 f x) ∧
      deriv (𝓕 ⇑f) = 𝓕 (fun x : ℝ => -2 * π * I * x * f x) ∧
      ∃ g : 𝓢(ℝ, ℂ), ⇑g = 𝓕 ⇑f) ∧
    (∀ (f : ℝ → ℂ), Integrable f → ∀ (a e w : ℝ), 0 < e →
      𝓕 (fun x => f (x-a)) w = 𝐞 (-(a*w)) • 𝓕 f w ∧
      𝓕 (fun x => 𝐞 (a*x) • f x) w = 𝓕 f (w-a) ∧
      𝓕 (fun x => f (e*x)) w = e⁻¹ • 𝓕 f (w/e)) ∧
    (𝓕 bell = bell) ∧
    (∀ (f g : ℝ → ℂ), Integrable f → Integrable g →
      (∫ x, 𝓕 f x * g x) = (∫ y, f y * 𝓕 g y) ∧
      (∀ᵐ x, Integrable fun y => f (x-y) * g y) ∧
      Integrable (fun x => ∫ y, f (x-y) * g y) ∧
      ∀ w, 𝓕 (fun x => ∫ y, f (x-y) * g y) w = 𝓕 f w * 𝓕 g w) :=
  ⟨derivatives, fun f _ => changes f, gaussian, @products⟩

end
end Arche.Lessons.Transform.Rules

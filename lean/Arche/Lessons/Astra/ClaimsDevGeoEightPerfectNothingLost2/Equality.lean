import Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost2.Tents

open Asymptotics Filter MeasureTheory Real
open scoped FourierTransform

set_option maxHeartbeats 800000

namespace Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost2.Equality

noncomputable section

def lift (f : ℝ → ℝ) (x : ℝ) : ℂ := f x

def decay (g : ℝ → ℂ) (C : ℝ) : Prop := ∀ x, ‖g x‖ ≤ C/(1+|x|)^2

structure Sharp (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  bounds : ∃ C : ℝ, decay (lift f) C ∧ decay (𝓕 (lift f)) C
  outside : ∀ x, 2 ≤ |x| → f x ≤ 0
  freq : ∀ y, (𝓕 (lift f) y).im = 0 ∧ 0 ≤ (𝓕 (lift f) y).re
  origin : 0 < (𝓕 (lift f) 0).re
  equality : (𝓕 (lift f) 0).re = 2*f 0

private theorem abs_large : ∀ᶠ x : ℝ in cocompact ℝ, 1 ≤ |x| :=
  by
    have ht : Tendsto (fun x : ℝ => ‖x‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
    simpa only [Real.norm_eq_abs] using ht.eventually_ge_atTop (1 : ℝ)

private theorem bigO {g : ℝ → ℂ} {C : ℝ} (hg : decay g C) :
    g =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2 : ℝ))) := by
  apply isBigO_iff.mpr
  refine ⟨|C|, ?_⟩
  filter_upwards [abs_large] with x hx
  have hp : 0 < |x| := by linarith
  simp only [Real.rpow_neg hp.le, Real.rpow_two, Real.norm_eq_abs, abs_inv, abs_pow, abs_abs]
  have he : |x|^2 ≤ (1+|x|)^2 := by nlinarith [abs_nonneg x]
  calc
    ‖g x‖ ≤ C/(1+|x|)^2 := hg x
    _ ≤ |C|/(1+|x|)^2 := div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ _ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (abs_nonneg C) (by positivity) he

private theorem scaled_decay {g : ℝ → ℂ} {C : ℝ} (hg : decay g C) (a : ℝ) (ha : 0 < a) :
    decay (fun x => g (a*x)) (|C| * (max 1 a⁻¹)^2) := by
  intro x
  have h₀ : 0 ≤ |C| := abs_nonneg _
  have h₁ : 0 ≤ |x| := abs_nonneg _
  have h₂ : 1 + |x| ≤ max 1 a⁻¹ * (1 + |a*x|) := by
    rw [abs_mul, abs_of_pos ha]
    have h₃ : 1 ≤ max 1 a⁻¹ := le_max_left (1 : ℝ) a⁻¹
    have h₄ : 1 ≤ max 1 a⁻¹ * a := by
      have hh := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) a⁻¹) ha.le
      simpa [inv_mul_cancel₀ ha.ne'] using hh
    nlinarith [mul_nonneg (sub_nonneg.mpr h₄) h₁]
  have h₃ := pow_le_pow_left₀ (show 0 ≤ 1 + |x| by positivity) h₂ 2
  rw [mul_pow] at h₃
  have hp : 0 < (1+|a*x|)^2 := by positivity
  have hq : 0 < (1+|x|)^2 := by positivity
  refine (hg (a*x)).trans ((div_le_div_of_nonneg_right (le_abs_self C) hp.le).trans ?_)
  rw [div_le_div_iff₀ hp hq]
  calc
    |C| * (1+|x|)^2 ≤ |C| * (max 1 a⁻¹)^2*(1+|a*x|)^2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₃ h₀

private theorem zeroes {f : ℝ → ℝ} (h : Sharp f) (j : ℤ) (hj : j ≠ 0) :
    f (2*j) = 0 ∧ 𝓕 (lift f) ((j : ℝ)/2) = 0 := by
  let g (x : ℝ) := lift f (2*x)
  obtain ⟨C,hC,hF⟩ := h.bounds
  have hg : Continuous g := (Complex.continuous_ofReal.comp h.cont).comp (by fun_prop)
  have hgD := scaled_decay hC 2 (by norm_num)
  have hF' := scaled_decay hF (1/2) (by norm_num)
  have hfE (y : ℝ) : 𝓕 g y = (1/2 : ℝ) • 𝓕 (lift f) (y/2) := by
    simpa [g] using Tents.dilation 2 (by norm_num) (lift f) y
  have hfD : decay (𝓕 g) (|C| * (max 1 ((1/2 : ℝ)⁻¹))^2) := by
    intro x
    rw [hfE, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    apply (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1/2 : ℝ) ≤ 1)).trans
    simpa [div_eq_mul_inv, mul_comm] using hF' x
  have hp : (∑' j : ℤ, g j) = ∑' j : ℤ, 𝓕 g j := by
    simpa [AddCircle.fourier_apply] using
      Real.tsum_eq_tsum_fourier_of_rpow_decay hg (by norm_num : (1 : ℝ) < 2)
        (bigO hgD) (bigO hfD) 0
  have sg : Summable (fun j : ℤ => g j) :=
    summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
      ((bigO hgD).comp_tendsto Int.tendsto_coe_cofinite)
  have sf : Summable (fun j : ℤ => 𝓕 g j) :=
    summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
      ((bigO hfD).comp_tendsto Int.tendsto_coe_cofinite)
  have ss : Summable (fun j : ℤ => (𝓕 g j - g j).re) :=
    Complex.reCLM.summable (sf.sub sg)
  have nonpos (k : ℤ) (hk : k ≠ 0) : (g k).re ≤ 0 := by
    have e : (1 : ℝ) ≤ |(k : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |k| from Int.one_le_abs hk)
    simpa [g, lift] using h.outside (2*k) (by rw [abs_mul]; norm_num; linarith)
  have nonneg (k : ℤ) : 0 ≤ (𝓕 g k).re := by
    rw [hfE, Complex.real_smul, Complex.mul_re]
    simpa using h.freq ((k : ℝ)/2) |>.2
  have origin : (𝓕 g (0 : ℝ)).re = (g 0).re := by
    rw [hfE, zero_div, Complex.real_smul, Complex.mul_re]
    simp [g, lift, h.equality]
  have mono (k : ℤ) : 0 ≤ (𝓕 g k - g k).re := by
    by_cases hk : k = 0
    · simp [hk, Complex.sub_re, origin]
    · rw [Complex.sub_re]
      linarith [nonpos k hk, nonneg k]
  have z := ss.le_tsum j (fun k _ => mono k)
  rw [← Complex.re_tsum (sf.sub sg), sf.tsum_sub sg, hp, sub_self, Complex.zero_re, Complex.sub_re] at z
  have za : (g j).re = 0 := by linarith [nonpos j hj, nonneg j]
  have zb : (𝓕 g j).re = 0 := by linarith [nonpos j hj, nonneg j]
  rw [hfE, Complex.real_smul, Complex.mul_re] at zb
  constructor
  · simpa [g, lift] using za
  · apply Complex.ext
    · simpa using zb
    · simpa using (h.freq ((j : ℝ)/2)).1

def stretched (x : ℝ) : ℝ := max 0 (1 - |x/2|)

private theorem stretchedFT (y : ℝ) :
    𝓕 (lift stretched) y = (2 : ℂ) * (sinc (π*(2*y)) : ℂ)^2 := by
  have ee : lift stretched = fun x => Tents.unitTent ((1/2)*x) := by
    funext x
    unfold lift stretched Tents.unitTent
    rw [max_comm, show x/2 = (1/2)*x by ring]
  rw [ee, Tents.dilation _ (by norm_num), Tents.tent_transform]
  norm_num [Complex.real_smul]
  ring_nf

private theorem sharp_stretched : Sharp stretched := by
  have hc : Continuous stretched := by unfold stretched; fun_prop
  have vf : 𝓕 (lift stretched) 0 = 2 := by norm_num [stretchedFT]
  refine ⟨hc, ⟨9, ?_, ?_⟩, ?_, ?_, by norm_num [vf], by norm_num [vf,stretched]⟩
  · intro x
    have hn : 0 ≤ stretched x := le_max_left _ _
    rw [lift, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
    by_cases hx : |x| ≤ 2
    · have h₁ : stretched x ≤ 1 := max_le (by norm_num) (by linarith [abs_nonneg (x/2)])
      have h₂ : 1 ≤ (9 : ℝ)/(1+|x|)^2 := by
        apply (le_div_iff₀ (by positivity)).mpr
        nlinarith [abs_nonneg x]
      exact h₁.trans h₂
    · have h₁ : stretched x = 0 := by
        rw [stretched, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact max_eq_left (by linarith)
      rw [h₁]
      positivity
  · intro y
    rw [stretchedFT, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    norm_num
    rw [← sq_abs (sinc (π*(2*y)))]
    have hs := abs_sinc_le_one (π*(2*y))
    by_cases hy : |y| ≤ 1
    · apply (le_div_iff₀ (by positivity)).mpr
      have h₁ : (1+|y|)^2 ≤ 4 := by nlinarith [abs_nonneg y]
      have h₂ : |sinc (π*(2*y))|^2 ≤ 1 := by nlinarith [abs_nonneg (sinc (π*(2*y)))]
      calc
        2*|sinc (π*(2*y))|^2*(1+|y|)^2 ≤ 2*1*4 :=
          mul_le_mul (by linarith) h₁ (by positivity) (by norm_num)
        _ ≤ 9 := by norm_num
    · have hn : 0 < |y| := by linarith
      have hy' : y ≠ 0 := abs_ne_zero.mp hn.ne'
      rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero (mul_ne_zero (by norm_num) hy')), abs_div]
      have h₁ : |y| ≤ |π*(2*y)| := by
        rw [abs_mul, abs_mul, abs_of_pos pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith [pi_gt_three]
      have h₂ : |sin (π*(2*y))| / |π*(2*y)| ≤ 1/|y| :=
        (div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)).trans
          (div_le_div_of_nonneg_left (by norm_num) hn h₁)
      have h₃ : (1+|y|)/|y| ≤ 2 := by
        apply (div_le_iff₀ hn).mpr
        linarith
      apply (le_div_iff₀ (by positivity)).mpr
      have h₄ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 1+|y| by positivity)
      have e : (1 / |y|)*(1+|y|) = (1+|y|)/|y| := by
        rw [div_mul_eq_mul_div, one_mul]
      rw [e] at h₄
      have h₅ := pow_le_pow_left₀ (show 0 ≤ |sin (π*(2*y))| / |π*(2*y)| * (1+|y|) by positivity)
        (h₄.trans h₃) 2
      calc
        _ = 2*(|sin (π*(2*y))| / |π*(2*y)| * (1+|y|))^2 := by rw [mul_pow, mul_assoc]
        _ ≤ 2*2^2 := mul_le_mul_of_nonneg_left h₅ (by norm_num)
        _ ≤ 9 := by norm_num
  · intro x hx
    rw [stretched, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (max_eq_left (by linarith)).le
  · intro y
    rw [stretchedFT, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩

theorem must_vanish :
    (∀ f, Sharp f → f 4 = 0 ∧ 𝓕 (lift f) 4 = 0 ∧ 𝓕 (lift f) (1/2) = 0) ∧
    Sharp stretched ∧ stretched 1 ≠ 0 ∧ 𝓕 (lift stretched) (1/4) ≠ 0 := by
  refine ⟨?_, sharp_stretched, by norm_num [stretched], ?_⟩
  · intro f h
    exact ⟨by convert (zeroes h 2 (by norm_num)).1 using 2; norm_num,
      by convert (zeroes h 8 (by norm_num)).2 using 2; norm_num,
      by convert (zeroes h 1 (by norm_num)).2 using 2; norm_num⟩
  · rw [stretchedFT, show π*(2*(1/4)) = π/2 by ring,
      sinc_of_ne_zero (by positivity : 0 < π/2).ne', sin_pi_div_two]
    apply mul_ne_zero (by norm_num)
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (div_ne_zero one_ne_zero (by positivity : 0 < π/2).ne'))

end

end Arche.Lessons.Astra.ClaimsDevGeoEightPerfectNothingLost2.Equality

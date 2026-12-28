import Arche.Lessons.Transform.Rules
import Arche.Lessons.Transform.InversionCommuting

namespace Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack2.Rules

open Arche.Lessons.Transform Arche.Lessons.Transform.Rules
open MeasureTheory Real FourierTransform
open scoped SchwartzMap Real
open Complex (I)
noncomputable section

abbrev S := 𝓢(ℝ, ℂ)

lemma scale (f : ℝ → ℂ) (w : ℝ) : 𝓕 (fun x => f (2*x)) w = 𝓕 f (w/2) / 2 := by
  rw [(changes f 0 2 w (by norm_num)).2.2, Complex.real_smul]
  push_cast
  ring

lemma phase : (𝐞 (-(5*1)) : ℂ) = 1 := by
  rw [Real.fourierChar_apply]
  convert Complex.exp_int_mul_two_pi_mul_I (-5) using 2
  push_cast
  ring

lemma possible : ∃ f : S, 𝓕 f 0 = 6 ∧ 𝓕 f 1 = 4 := by
  obtain ⟨g, hg⟩ := InversionCommuting.bellSchwartz
  change ⇑g = bell at hg
  let u := (6 : ℂ) • g + (4 / bell 1 - 6) • InversionCommuting.X g
  refine ⟨𝓕⁻ u, ?_⟩
  rw [fourier_fourierInv_eq]
  simp only [u, add_apply, smul_apply, smul_eq_mul, InversionCommuting.Xval,
    Complex.real_smul, hg, Complex.ofReal_zero, Complex.ofReal_one]
  have nz : bell 1 ≠ 0 := Complex.exp_ne_zero _
  rw [show bell 0 = 1 by simp [bell]]
  constructor
  · ring
  · field_simp
    ring

theorem read_the_table :
    (∃ f : S, 𝓕 f 0 = 6 ∧ 𝓕 f 1 = 4) ∧
    ∀ f : S, 𝓕 f 0 = 6 → 𝓕 f 1 = 4 →
      𝓕 (fun x => f (2*x)) 2 = 2 ∧
      𝓕 (fun x => f (x-5)) 1 = 4 ∧
      𝓕 (fun x : ℝ => Complex.exp (2*π*I*x) * f x) 1 = 6 := by
  refine ⟨possible, fun f h0 h1 => ?_⟩
  change 𝓕 ⇑f 0 = 6 at h0
  change 𝓕 ⇑f 1 = 4 at h1
  refine ⟨?_, ?_, ?_⟩
  · rw [scale, div_self (by norm_num : (2:ℝ) ≠ 0), h1]
    norm_num
  · rw [(changes f 5 2 1 (by norm_num)).1, Circle.smul_def, phase, one_smul, h1]
  · have e := (changes f 1 2 1 (by norm_num)).2.1
    rw [sub_self, h0] at e
    rw [← e]
    apply congrArg (fun q : ℝ → ℂ => 𝓕 q 1)
    funext x
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    push_cast
    ring_nf

lemma shifted : ∃ f : S, (∀ x, (f x).im = 0 ∧ 0 < (f x).re) ∧
    (𝓕 f 1).im = 0 ∧ (𝓕 f 1).re < 0 := by
  obtain ⟨g, hg⟩ := InversionCommuting.bellSchwartz
  change ⇑g = bell at hg
  have ht : (fun x : ℝ => x-1/2).HasTemperateGrowth := by fun_prop
  have hi : Isometry (fun x : ℝ => x-1/2) :=
    Isometry.of_dist_eq (fun x y => by simp [dist_eq_norm])
  refine ⟨SchwartzMap.compCLMOfAntilipschitz ℂ ht hi.antilipschitzWith g, ?_, ?_⟩
  · intro x
    change (g (x-1/2)).im = 0 ∧ 0 < (g (x-1/2)).re
    rw [hg, bell, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp]
    exact ⟨rfl, Real.exp_pos _⟩
  · change (𝓕 (fun x : ℝ => g (x-1/2)) 1).im = 0 ∧ (𝓕 (fun x : ℝ => g (x-1/2)) 1).re < 0
    rw [hg, (changes bell (1/2) 1 1 zero_lt_one).1, Circle.smul_def,
      Real.fourierChar_apply, show 2*π*(-(1/2*1)) = -π by ring, Complex.ofReal_neg,
      neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, gaussian, smul_eq_mul,
      bell, ← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    rw [inv_neg, inv_one, neg_one_mul, Complex.neg_re, Complex.neg_im, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨neg_zero, neg_lt_zero.mpr (Real.exp_pos _)⟩

lemma even (f : S) (hr : ∀ x, (f x).im = 0) (he : ∀ x, f (-x) = f x) (w : ℝ) :
    𝓕 f w = ↑(∫ x, (f x).re * Real.cos (2*π*w*x) : ℝ) ∧ (𝓕 f w).im = 0 := by
  suffices eq : 𝓕 ⇑f w = ↑(∫ x, (f x).re * Real.cos (2*π*w*x) : ℝ) by
    exact ⟨eq, by change (𝓕 ⇑f w).im = 0; rw [eq]; rfl⟩
  let g (x : ℝ) := K w x * f x
  have hg : Integrable g := by
    refine f.integrable.norm.mono' (Continuous.aestronglyMeasurable (by unfold g K; fun_prop)) ?_
    filter_upwards with x
    simp [g, K]
  have e : 𝓕 ⇑f w = ∫ x, g x := by
    simp only [fourier_real_eq, g, K, Circle.smul_def, smul_eq_mul]
  rw [e, ← integral_complex_ofReal]
  apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
  rw [two_mul, ← integral_const_mul]
  conv_lhs => rhs; rw [← integral_neg_eq_self g]
  rw [← integral_add hg hg.comp_neg]
  apply integral_congr_ae
  filter_upwards with x
  have re : ((f x).re : ℂ) = f x := by
    apply Complex.ext <;> simp [hr]
  simp only [g, he x, K, Real.fourierChar_apply, neg_mul, neg_neg, mul_neg,
    Complex.ofReal_neg,
    ← Complex.cos_add_sin_I, Complex.ofReal_mul, re, Complex.ofReal_cos]
  rw [← neg_mul, ← Complex.cos_sub_sin_I]
  ring

lemma initial (f : ℝ → ℂ) : 𝓕 f 0 = ∫ x, f x := by
  simp [fourier_real_eq]

theorem what_the_transform_keeps :
    (∀ (f : S) (a w : ℝ), ‖𝓕 (fun x => f (x-a)) w‖ = ‖𝓕 f w‖) ∧
    (∀ f : S, (∀ x, (f x).im = 0) → (∀ x, f (-x) = f x) → ∀ w : ℝ,
      𝓕 f w = ↑(∫ x, (f x).re * Real.cos (2*π*w*x) : ℝ) ∧ (𝓕 f w).im = 0) ∧
    (∀ f : S, (∀ w : ℝ, 𝓕 (deriv ⇑f) w = 2*π*I*w*𝓕 f w) ∧
      𝓕 (deriv ⇑f) 0 = 0 ∧ (∫ x, deriv ⇑f x) = 0) ∧
    (∃ f : S, (∀ x, (f x).im = 0 ∧ 0 < (f x).re) ∧ (𝓕 f 1).im = 0 ∧ (𝓕 f 1).re < 0) ∧
    (∃ f : S, (∫ x, f x) = 1) ∧
    ∀ f : S, (∫ x, f x) = 1 → 𝓕 (fun x => f (2*x)) 0 = 1/2 ∧
      𝓕 (fun x => f (2*x)) 0 ≠ 2 := by
  refine ⟨?_, even, ?_, shifted, ?_, ?_⟩
  · intro f a w
    rw [(changes f a 1 w zero_lt_one).1, Circle.smul_def, smul_eq_mul, norm_mul]
    simp
    rfl
  · intro f
    rw [← initial]
    simp [(derivatives f).1]
  · obtain ⟨g,hg⟩ := InversionCommuting.bellSchwartz
    change ⇑g = bell at hg
    refine ⟨g, ?_⟩
    rw [← initial, hg, gaussian]
    simp [bell]
  · intro f hf
    rw [scale, zero_div, initial, hf]
    norm_num

end
end Arche.Lessons.Astra.ClaimsDevAnaTransformInversionFourTimesBack2.Rules

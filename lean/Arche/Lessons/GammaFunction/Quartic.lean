import Mathlib
open Real Set Filter MeasureTheory Topology
namespace Arche.Lessons.GammaFunction.Quartic

lemma betaChange {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    Gamma x * Gamma (1-x) = ∫ s in Ioi (0:ℝ), s^(x-1)/(1+s) := by
  let g := fun t : ℝ => t^(x-1)*(1-t)^(-x)
  have beta : Gamma x * Gamma (1-x) = ∫ t in Ioo (0:ℝ) 1, g t := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
      ← integral_complex_ofReal]
    have b := Complex.betaIntegral_eq_Gamma_mul_div (x:ℂ) ↑(1-x)
      (by simpa using hx) (by simpa using sub_pos.mpr h1)
    rw [← Complex.ofReal_add, add_sub_cancel, Complex.ofReal_one, Complex.Gamma_one,
      div_one, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo] at b
    rw [← b]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    unfold g
    rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
    push_cast
    ring_nf
  let f := fun s : ℝ => s/(1+s)
  have im : f '' Ioi 0 = Ioo 0 1 := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      change 0 < s at hs
      exact ⟨by unfold f; positivity, (div_lt_one (by positivity : 0 < 1+s)).2 (by linarith)⟩
    · intro ht
      have h := sub_pos.mpr ht.2
      refine ⟨t/(1-t), div_pos ht.1 h, ?_⟩
      unfold f
      have k := ht.1
      field_simp
      ring
  have inj : InjOn f (Ioi 0) := by
    intro a ha b hb e
    change 0 < a at ha
    change 0 < b at hb
    unfold f at e
    field_simp at e
    linarith
  have der : ∀ s ∈ Ioi 0, HasDerivWithinAt f (1/(1+s)^2) (Ioi 0) s := by
    intro s hs
    change 0 < s at hs
    convert ((hasDerivAt_id' s).div ((hasDerivAt_id' s).const_add 1)
      (by positivity)).hasDerivWithinAt using 1
    ring
  rw [beta, ← im, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi der inj]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  change 0 < s at hs
  have k : 0 < 1+s := by positivity
  unfold g f
  rw [smul_eq_mul, abs_of_pos (by positivity),
    show 1-s/(1+s) = 1/(1+s) by field_simp; ring,
    div_rpow hs.le k.le, div_rpow zero_le_one k.le, one_rpow,
    rpow_sub_one k.ne', rpow_neg k.le]
  field_simp

lemma power (m : ℕ) (hm : 2 ≤ m) :
    (∫ x in Ioi (0:ℝ), 1/(1+x^m)) = (π/m)/sin (π/m) := by
  have h : (1:ℝ) < m := by exact_mod_cast hm
  have p : 0 < (m:ℝ) := by linarith
  have a : 0 < 1/(m:ℝ) := by positivity
  have b := div_lt_one p |>.mpr h
  have r := (betaChange a b).symm.trans (Gamma_mul_Gamma_one_sub _)
  rw [← integral_comp_rpow_Ioi_of_pos (g := fun x : ℝ => 1/(1+x^m)) a,
    show (π/m)/sin (π/m) = (1/(m:ℝ)) * (π/sin (π*(1/m))) by rw [mul_one_div]; ring,
    ← r, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have e : (s^(1/(m:ℝ)))^m = s := by
    rw [← rpow_natCast, ← rpow_mul (show 0 ≤ s from le_of_lt hs)]
    simp [p.ne']
  rw [smul_eq_mul, e]
  ring

/-- x.ana.gamma.quartic.solution -/
theorem quartic :
    (∀ m : ℕ, 2 ≤ m → (∫ x in Ioi (0:ℝ), 1/(1+x^m)) = (π/m)/sin (π/m)) ∧
    (∫ x in Ioi (0:ℝ), 1/(1+x^4)) = π*√2/4 := by
  refine ⟨power, ?_⟩
  rw [power 4 (by decide)]
  norm_num [sin_pi_div_four]
  field_simp
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
end Arche.Lessons.GammaFunction.Quartic

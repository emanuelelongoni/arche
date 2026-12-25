import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ZetaValues

set_option autoImplicit false

namespace Arche.Developments.OneEntryForEach.Claim5

open Set MeasureTheory Real

/-!
Certificate for the claim `m5` of `dev.lin.spectral.infinite.one-entry-for-each-number`, stated in
the problem "A string and the odd squares", parts (c) and (d).

The function `f` is continued to the interval from `-π` to `π` as an odd function `G`. Parseval's
identity for the Fourier series of `G` is the formula.
-/

/-- The odd continuation of a function from `[0, π]` to `[-π, π]`. -/
noncomputable def odd (F : ℝ → ℝ) (x : ℝ) : ℝ := if 0 < x then F x else -F (-x)

/-- An integral from `-π` to `π` that contains the odd continuation, as an integral from 0 to `π`. -/
theorem integral_split {F : ℝ → ℝ} (hF : Continuous F) {w : ℝ → ℂ} (hw : Continuous w) :
    ∫ x in (-π)..π, w x * (odd F x : ℂ) = ∫ x in (0 : ℝ)..π, (w x - w (-x)) * (F x : ℂ) := by
  have hpi := pi_pos.le
  have e1 : ∀ x ∈ Ioo (-π) 0, w x * (odd F x : ℂ) = w x * ((-F (-x) : ℝ) : ℂ) := by
    intro x hx
    rw [odd, ite_eq_right hx.2.not_gt]
  have e2 : ∀ x ∈ Ioo 0 π, w x * (odd F x : ℂ) = w x * (F x : ℂ) := by
    intro x hx
    rw [odd, ite_eq_left hx.1]
  have c1 : Continuous fun x => w x * ((-F (-x) : ℝ) : ℂ) := by fun_prop
  have c2 : Continuous fun x => w x * (F x : ℂ) := by fun_prop
  have c3 : Continuous fun x => w (-x) * (F x : ℂ) := by fun_prop
  have i1 : IntervalIntegrable (fun x => w x * (odd F x : ℂ)) volume (-π) 0 := by
    refine (c1.intervalIntegrable _ _).congr_ae ?_
    rw [uIoc_of_le (by linarith), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using (e1 x hx).symm
  have i2 : IntervalIntegrable (fun x => w x * (odd F x : ℂ)) volume 0 π := by
    refine (c2.intervalIntegrable _ _).congr_ae ?_
    rw [uIoc_of_le hpi, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using (e2 x hx).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_Ioo_of_le (by linarith) e1,
    intervalIntegral.integral_congr_Ioo_of_le hpi e2]
  have h := intervalIntegral.integral_comp_neg (a := -π) (b := 0)
    (fun x => w (-x) * ((-F x : ℝ) : ℂ))
  simp only [neg_neg, neg_zero] at h
  rw [h, ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (c2.intervalIntegrable _ _)]
  congr 1
  funext x
  push_cast
  ring

/-- The integral of the square of the odd continuation. -/
theorem integral_sq {F : ℝ → ℝ} (hF : Continuous F) :
    ∫ x in (-π)..π, ‖(odd F x : ℂ)‖ ^ 2 = 2 * ∫ x in (0 : ℝ)..π, F x ^ 2 := by
  have hpi := pi_pos.le
  have e1 : ∀ x ∈ Ioo (-π) 0, ‖(odd F x : ℂ)‖ ^ 2 = F (-x) ^ 2 := by
    intro x hx
    rw [odd, ite_eq_right hx.2.not_gt, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq]
  have e2 : ∀ x ∈ Ioo 0 π, ‖(odd F x : ℂ)‖ ^ 2 = F x ^ 2 := by
    intro x hx
    rw [odd, ite_eq_left hx.1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have c1 : Continuous fun x => F (-x) ^ 2 := by fun_prop
  have c2 : Continuous fun x => F x ^ 2 := by fun_prop
  have i1 : IntervalIntegrable (fun x => ‖(odd F x : ℂ)‖ ^ 2) volume (-π) 0 := by
    refine (c1.intervalIntegrable _ _).congr_ae ?_
    rw [uIoc_of_le (by linarith), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using (e1 x hx).symm
  have i2 : IntervalIntegrable (fun x => ‖(odd F x : ℂ)‖ ^ 2) volume 0 π := by
    refine (c2.intervalIntegrable _ _).congr_ae ?_
    rw [uIoc_of_le hpi, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using (e2 x hx).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_Ioo_of_le (by linarith) e1,
    intervalIntegral.integral_congr_Ioo_of_le hpi e2,
    intervalIntegral.integral_comp_neg (fun x => F x ^ 2)]
  simp only [neg_neg, neg_zero]
  ring

/-- The odd continuation is measurable and bounded, so its square has a finite integral. -/
theorem memLp_odd {F : ℝ → ℝ} (hF : Continuous F) :
    MemLp (fun x => (odd F x : ℂ)) 2 (volume.restrict (Ioc (-π) π)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn
    hF.continuousOn
  have hm : Measurable (odd F) :=
    Measurable.ite measurableSet_Ioi hF.measurable (by fun_prop)
  refine MemLp.of_bound (Complex.measurable_ofReal.comp hm).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Complex.norm_real, odd]
  split_ifs
  · exact hC x ⟨hx.1.le, hx.2⟩
  · rw [norm_neg]
    exact hC (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- The Fourier coefficients of the odd continuation. -/
theorem coeff (F : ℝ → ℝ) (hF : Continuous F) (hab : -π < π) (n : ℤ) :
    ‖AddCircle.fourierCoeffOn hab (fun x => (odd F x : ℂ)) n‖ ^ 2 =
      (∫ x in (0 : ℝ)..π, F x * sin (n * x)) ^ 2 / π ^ 2 := by
  have hw : ∀ x : ℝ, (AddCircle.fourier (-n) (x : AddCircle (π - -π)) : ℂ) =
      Complex.exp (((-(n * x) : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [AddCircle.fourier_coe_apply]
    congr 1
    have : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    push_cast
    field_simp
    ring
  have hd : ∀ x : ℝ, (Complex.exp (((-(n * x) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-(n * -x) : ℝ) : ℂ) * Complex.I)) * (F x : ℂ) =
      (-2 * Complex.I) * ((F x * sin (n * x) : ℝ) : ℂ) := by
    intro x
    rw [show (-(n * -x) : ℝ) = n * x by ring, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp_rw [smul_eq_mul, hw]
  rw [integral_split hF (by fun_prop)]
  simp_rw [hd]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, norm_smul, norm_mul,
    norm_mul, Complex.norm_I, Complex.norm_real, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  simp only [norm_neg, Complex.norm_ofNat]
  have := pi_ne_zero
  field_simp
  ring

/-- The formula for a function that is continuous on the whole line. -/
theorem parseval {F : ℝ → ℝ} (hF : Continuous F) :
    HasSum (fun n : ℕ => 2 / π * (∫ x in (0 : ℝ)..π, F x * sin ((n + 1 : ℕ) * x)) ^ 2)
      (∫ x in (0 : ℝ)..π, F x ^ 2) := by
  have hab : -π < π := by linarith [pi_pos]
  have h := AddCircle.hasSum_sq_fourierCoeffOn hab (memLp_odd hF)
  simp_rw [coeff F hF hab] at h
  rw [integral_sq hF] at h
  have h2 := (hasSum_nat_add_iff' 1).2 h.nat_add_neg
  have hneg : ∀ n : ℕ, ∫ x in (0 : ℝ)..π, F x * sin ((-(n : ℤ) : ℤ) * x) =
      -∫ x in (0 : ℝ)..π, F x * sin (n * x) := by
    intro n
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext x
    push_cast
    rw [neg_mul, sin_neg]
    ring
  simp only [hneg] at h2
  convert h2.mul_left π using 1
  · funext n
    push_cast
    have := pi_ne_zero
    field_simp
    ring
  · have := pi_ne_zero
    simp
    field_simp
    ring

/-- The sum of `1/n ^ 2` over the odd numbers. -/
theorem hasSum_odd : HasSum (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 8) := by
  have h := hasSum_zeta_two
  have he : HasSum (fun k : ℕ => 1 / ((2 * k : ℕ) : ℝ) ^ 2) (1 / 4 * (π ^ 2 / 6)) := by
    convert h.mul_left (1 / 4) using 1
    funext k
    push_cast
    rw [mul_pow, one_div_mul_one_div]
    norm_num
  have ho : Summable fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 :=
    h.summable.comp_injective (i := fun k : ℕ => 2 * k + 1) fun a b hab => by simpa using hab
  have hs := (HasSum.even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) he ho.hasSum).unique h
  convert ho.hasSum using 1
  linarith

/-- The integral of `sin (n x)` from 0 to `π`. -/
theorem integral_sin_mul (n : ℕ) (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..π, sin (n * x) = (1 - (-1) ^ n) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x) hn', integral_sin]
  simp [cos_nat_mul_pi]
  field_simp

/-- The claim `m5`. The index `n + 1` runs through the numbers `1, 2, 3, ...`, and `2 k + 1` through
the odd ones. -/
theorem certificate :
    -- for every continuous `f` on `[0, π]`; `HasSum` says that the series converges to the value
    (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 π) →
      HasSum (fun n : ℕ => (∫ x in (0 : ℝ)..π, f x * sin ((n + 1 : ℕ) * x)) ^ 2)
        (π / 2 * ∫ x in (0 : ℝ)..π, f x ^ 2) ∧
      ∫ x in (0 : ℝ)..π, f x ^ 2 =
        2 / π * ∑' n : ℕ, (∫ x in (0 : ℝ)..π, f x * sin ((n + 1 : ℕ) * x)) ^ 2) ∧
    -- the integrals for `f = 1`
    (∀ n : ℕ, Odd n → ∫ x in (0 : ℝ)..π, sin (n * x) = 2 / n) ∧
    (∀ n : ℕ, Even n → ∫ x in (0 : ℝ)..π, sin (n * x) = 0) ∧
    -- the odd squares
    HasSum (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 8) := by
  refine ⟨fun f hf => ?_, fun n hn => ?_, fun n hn => ?_, hasSum_odd⟩
  · have hpi := pi_pos.le
    let F : ℝ → ℝ := IccExtend hpi ((Icc 0 π).domRestrict f)
    have hF : Continuous F := hf.domRestrict.Icc_extend'
    have hFf : ∀ x ∈ uIcc 0 π, F x = f x := fun x hx =>
      IccExtend_of_mem hpi _ (uIcc_of_le hpi ▸ hx)
    have h := parseval hF
    have e1 : ∀ n : ℕ, ∫ x in (0 : ℝ)..π, F x * sin ((n + 1 : ℕ) * x) =
        ∫ x in (0 : ℝ)..π, f x * sin ((n + 1 : ℕ) * x) := fun n =>
      intervalIntegral.integral_congr fun x hx => by simp only [hFf x hx]
    have e2 : ∫ x in (0 : ℝ)..π, F x ^ 2 = ∫ x in (0 : ℝ)..π, f x ^ 2 :=
      intervalIntegral.integral_congr fun x hx => by simp only [hFf x hx]
    simp only [e1, e2] at h
    refine ⟨?_, by rw [← h.tsum_eq, tsum_mul_left]⟩
    convert h.mul_left (π / 2) using 1
    funext n
    have := pi_ne_zero
    field_simp
  · rw [integral_sin_mul n hn.pos.ne', hn.neg_one_pow]
    norm_num
  · rcases eq_or_ne n 0 with rfl | h0
    · simp
    · rw [integral_sin_mul n h0, hn.neg_one_pow]
      simp

end Arche.Developments.OneEntryForEach.Claim5

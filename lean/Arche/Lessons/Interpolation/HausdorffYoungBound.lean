import Arche.Lessons.Interpolation.Stein
import Arche.Lessons.Transform.Plancherel

open MeasureTheory Set Filter Topology Complex FourierTransform
open scoped ENNReal NNReal
noncomputable section
namespace Arche.Lessons.Interpolation.HausdorffYoung
open SteinDuality Stein Defs

/-! Auxiliary file for **ana.interpolation.hausdorff-young.proof**: Step 1, the bound for
functions in `L¹ ∩ L^p`. -/

/-! ### The Fourier integral of an integrable function -/

/-- `f̂(ξ) = ∫ f(x) e^{-2πi x ξ} dx`. -/
def hat (f : ℝ → ℂ) (ξ : ℝ) : ℂ := ∫ x, f x * exp (-2 * Real.pi * I * x * ξ)

/-- This is the Fourier integral of Mathlib. -/
lemma hat_eq (f : ℝ → ℂ) : 𝓕 f = hat f := by
  ext ξ
  rw [Real.fourier_real_eq_integral_exp_smul, hat]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [smul_eq_mul]
  rw [mul_comm]; congr 2; push_cast; ring

lemma norm_wave (x ξ : ℝ) : ‖exp (-2 * Real.pi * I * x * ξ)‖ = 1 := by
  have : -2 * (Real.pi : ℂ) * I * x * ξ = ((-2 * Real.pi * x * ξ : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, norm_exp_ofReal_mul_I]

lemma hat_integrable {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    Integrable fun x : ℝ => f x * exp (-2 * Real.pi * I * x * ξ) :=
  hf.mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun x => (norm_wave x ξ).le)

lemma hat_continuous {f : ℝ → ℂ} (hf : Integrable f) : Continuous (hat f) :=
  continuous_of_dominated (fun ξ => (hat_integrable hf ξ).aestronglyMeasurable)
    (fun ξ => ae_of_all _ fun x => by rw [norm_mul, norm_wave, mul_one]) hf.norm
    (ae_of_all _ fun x => by fun_prop)

/-- `|f̂(ξ)| ≤ ‖f‖₁`. -/
lemma norm_hat_le (f : ℝ → ℂ) (ξ : ℝ) : ‖hat f ξ‖ ≤ ∫ x, ‖f x‖ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [norm_mul, norm_wave, mul_one]

lemma hat_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    hat (f + g) = hat f + hat g := by
  ext ξ
  simp only [hat, Pi.add_apply, add_mul]
  exact integral_add (hat_integrable hf ξ) (hat_integrable hg ξ)

lemma hat_smul (c : ℂ) (f : ℝ → ℂ) : hat (c • f) = c • hat f := by
  ext ξ
  simp only [hat, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul _ _

lemma hat_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    hat (f - g) = hat f - hat g := by
  ext ξ
  simp only [hat, Pi.sub_apply, sub_mul]
  exact integral_sub (hat_integrable hf ξ) (hat_integrable hg ξ)

lemma hat_congr {f g : ℝ → ℂ} (h : f =ᵐ[volume] g) : hat f = hat g := by
  ext ξ
  exact integral_congr_ae (h.mono fun x hx => by beta_reduce; rw [hx])

lemma eLpNorm_one {f : ℝ → ℂ} (hf : Integrable f) :
    eLpNorm f 1 volume = ENNReal.ofReal (∫ x, ‖f x‖) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable, ofReal_integral_norm_eq_lintegral_eNorm hf]

/-- The bound from `L¹` to `L^∞`. -/
lemma sup_bound {f : ℝ → ℂ} (hf : Integrable f) : eLpNorm (hat f) ∞ volume ≤ eLpNorm f 1 volume := by
  rw [eLpNorm_one hf]
  refine (eLpNorm_le_of_ae_bound (hat_continuous hf).aestronglyMeasurable
    (ae_of_all _ (norm_hat_le f))).trans (by simp)

/-- Plancherel's theorem on `L¹ ∩ L²`. -/
lemma plancherel_bound {f : ℝ → ℂ} (hf : Integrable f) (h2 : MemLp f 2 volume) :
    eLpNorm (hat f) 2 volume = eLpNorm f 2 volume := by
  obtain ⟨-, F, -, -, -, hn, hF⟩ := Transform.Plancherel.plancherel
  have h := hF f hf h2
  rw [hat_eq] at h
  have hn' := hn (h2.toLp f)
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae h, eLpNorm_congr_ae h2.coeFn_toLp] at hn'
  refine (ENNReal.toReal_eq_toReal_iff' ?_ h2.eLpNorm_lt_top.ne).mp hn'
  rw [← eLpNorm_congr_ae h]; exact (Lp.memLp _).eLpNorm_lt_top.ne

/-! ### Functions with finitely many values: the cited inequality -/

/-- The Fourier integral as an operator on simple functions. -/
def op : simples (volume : Measure ℝ) →ₗ[ℂ] (ℝ →ₘ[volume] ℂ) where
  toFun f := AEEqFun.mk (hat f)
    (hat_continuous (memLp_one_iff_integrable.mp (simple_memLp f.2 1))).aestronglyMeasurable
  map_add' f g := by
    rw [AEEqFun.mk_add_mk]
    congr 1
    exact hat_add (memLp_one_iff_integrable.mp (simple_memLp f.2 1))
      (memLp_one_iff_integrable.mp (simple_memLp g.2 1))
  map_smul' c f := by
    rw [RingHom.id_apply, AEEqFun.smul_mk]
    congr 1
    exact hat_smul c f

/-- The cited inequality (Step 1 of `x.ana.sobolev.hausdorff-young.solution`), from the theorem of
Riesz and Thorin with the endpoints `(1, ∞)` and `(2, 2)`. -/
lemma simple_bound {p p' : ℝ≥0∞} [hpp : p.HolderConjugate p'] (hp : 1 < p) (hp2 : p ≤ 2)
    {f : ℝ → ℂ} (hf : f ∈ simples volume) : eLpNorm (hat f) p' volume ≤ eLpNorm f p volume := by
  have hop : ∀ (f : simples (volume : Measure ℝ)) (s : ℝ≥0∞),
      eLpNorm (op f) s volume = eLpNorm (hat f) s volume := fun f s =>
    eLpNorm_congr_ae (AEEqFun.coeFn_mk _ _)
  have hint : ∀ f ∈ simples (volume : Measure ℝ), Integrable f := fun f hf =>
    memLp_one_iff_integrable.mp (simple_memLp hf 1)
  rcases hp2.eq_or_lt with rfl | hp2
  · obtain rfl : p' = 2 := ENNReal.HolderConjugate.unique 2 p' 2
    exact (plancherel_bound (hint f hf) (simple_memLp hf 2)).le
  -- `1/p = 1 - θ/2`
  have hpt : p ≠ ∞ := (hp2.trans ENNReal.ofNat_lt_top).ne
  set r := p.toReal with hr
  have hr1 : 1 < r := by
    rw [hr, ← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal (by simp) hpt).mpr hp
  have hr2 : r < 2 := by
    rw [hr, ← ENNReal.toReal_ofNat 2]; exact (ENNReal.toReal_lt_toReal hpt (by simp)).mpr hp2
  have hpr : p⁻¹ = ENNReal.ofReal r⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by linarith), hr, ENNReal.ofReal_toReal hpt]
  set θ := 2 * (1 - r⁻¹) with hθ
  have hri : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  have hri' : 1 / 2 < r⁻¹ := by rw [one_div]; exact inv_strictAnti₀ (by linarith) hr2
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ < 1 := by linarith
  have htwo : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
  have e1 : p⁻¹ = ENNReal.ofReal (1 - θ) * 1⁻¹ + ENNReal.ofReal θ * 2⁻¹ := by
    rw [htwo, inv_one, mul_one, ← ENNReal.ofReal_mul hθ0.le,
      ← ENNReal.ofReal_add (by linarith) (by positivity), hpr]
    congr 1; rw [hθ]; ring
  have e2 : p'⁻¹ = ENNReal.ofReal (1 - θ) * ∞⁻¹ + ENNReal.ofReal θ * 2⁻¹ := by
    have h1 : p'⁻¹ ≠ ∞ := by simpa using hpp.symm.ne_zero
    have h2 : p'⁻¹.toReal = 1 - r⁻¹ := by rw [conj_toReal (q := p), ENNReal.toReal_inv]
    rw [ENNReal.inv_top, mul_zero, zero_add, htwo, ← ENNReal.ofReal_mul hθ0.le,
      ← ENNReal.ofReal_toReal h1, h2]
    congr 1; rw [hθ]; ring
  have key := rieszThorin op (p₀ := 1) (p₁ := 2) (q₀ := ∞) (q₁ := 2) (p := p) (q := p')
    le_rfl (by norm_num) le_top (by norm_num) one_pos one_pos hθ0 hθ1
    (fun f => by rw [hop, ENNReal.ofReal_one, one_mul]; exact sup_bound (hint f f.2))
    (fun f => by
      rw [hop, ENNReal.ofReal_one, one_mul]
      exact (plancherel_bound (hint f f.2) (simple_memLp f.2 2)).le)
    e1 e2 ⟨f, hf⟩
  rw [hop] at key
  simpa using key

/-! ### Step 1 -/

/-- Functions with finitely many values that are `0` outside of bounded sets, with `|h_j| ≤ |f|`
and `h_j → f`. -/
lemma approximants {f : ℝ → ℂ} (hf : Measurable f) : ∃ h : ℕ → ℝ → ℂ,
    (∀ j, h j ∈ simples volume) ∧ (∀ j x, ‖h j x‖ ≤ ‖f x‖) ∧ (∀ (j : ℕ), ∀ x ∉ Icc (-(j : ℝ)) j, h j x = 0) ∧
    ∀ x, Tendsto (fun j => h j x) atTop (𝓝 (f x)) := by
  let D : ℕ → Set ℝ := fun j => Icc (-(j : ℝ)) j ∩ {x | ‖f x‖ ≤ j}
  have hD : ∀ j, MeasurableSet (D j) := fun j =>
    measurableSet_Icc.inter (measurableSet_le hf.norm measurable_const)
  have hb : ∀ j x, ‖(D j).indicator f x‖ ≤ (j : ℝ) := fun j x => by
    by_cases h : x ∈ D j
    · rw [indicator_of_mem h]; exact h.2
    · rw [indicator_of_notMem h, norm_zero]; positivity
  choose s hs hs' using fun j : ℕ =>
    exists_simple_approx (hf.indicator (hD j)) (hb j) (ε := 1 / ((j : ℝ) + 1)) (by positivity)
  have h0 : ∀ (j : ℕ), ∀ x ∉ Icc (-(j : ℝ)) j, s j x = 0 := fun j x hx => by
    have := hs' j x
    rw [indicator_of_notMem (fun h : x ∈ D j => hx h.1), norm_zero] at this
    exact norm_le_zero_iff.mp this
  refine ⟨fun j => s j, fun j => ⟨(s j).measurable, (s j).finite_range, ?_⟩,
    fun j x => (hs' j x).trans (norm_indicator_le_norm_self _ _), h0, fun x => ?_⟩
  · refine (measure_mono (t := Icc (-(j : ℝ)) j) fun x hx => ?_).trans_lt measure_Icc_lt_top
    by_contra h; exact hx (h0 j x h)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    obtain ⟨n, hn⟩ := exists_nat_ge (max |x| ‖f x‖)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop n] with j hj
    have hj' : (n : ℝ) ≤ j := by exact_mod_cast hj
    have hx : x ∈ D j := ⟨abs_le.mp (((le_max_left _ _).trans hn).trans hj'),
      ((le_max_right _ _).trans hn).trans hj'⟩
    have := hs j x
    rwa [indicator_of_mem hx, norm_sub_rev] at this

/-- Step 1: `‖f̂‖_{p'} ≤ ‖f‖_p` for `f ∈ L¹ ∩ L^p`. -/
lemma step1 {p p' : ℝ≥0∞} [hpp : p.HolderConjugate p'] (hp1 : 1 ≤ p) (hp2 : p ≤ 2) {f : ℝ → ℂ}
    (hf : Integrable f) : eLpNorm (hat f) p' volume ≤ eLpNorm f p volume := by
  rcases hp1.eq_or_lt with rfl | hp1
  · -- `p = 1`
    obtain rfl : p' = ∞ := ENNReal.HolderConjugate.unique 1 p' ∞
    exact sup_bound hf
  wlog hfm : Measurable f generalizing f
  · obtain ⟨g, hg, hfg⟩ := id hf.aestronglyMeasurable
    rw [hat_congr hfg, eLpNorm_congr_ae hfg]
    exact this (hf.congr hfg) hg.measurable
  have hp'0 : p' ≠ 0 := hpp.symm.ne_zero
  have hp't : p' ≠ ∞ := by
    rintro rfl
    exact hp1.ne' ((ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ p).mp rfl)
  have hs0 : 0 < p'.toReal := ENNReal.toReal_pos hp'0 hp't
  obtain ⟨h, hmem, hle, -, hlim⟩ := approximants hfm
  have hint : ∀ j, Integrable (h j) := fun j =>
    memLp_one_iff_integrable.mp (simple_memLp (hmem j) 1)
  -- `h_j → f` in `L¹`
  have hL1 : Tendsto (fun j => ∫ x, ‖(h j - f) x‖) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (F := fun j x => ‖(h j - f) x‖)
      (f := fun _ => (0 : ℝ)) (fun x => 2 * ‖f x‖)
      (fun j => ((hint j).sub hf).norm.aestronglyMeasurable) (hf.norm.const_mul 2)
      (fun j => ae_of_all _ fun x => by
        rw [norm_norm, Pi.sub_apply]
        linarith [norm_sub_le (h j x) (f x), hle j x])
      (ae_of_all _ fun x => tendsto_iff_norm_sub_tendsto_zero.mp (hlim x))
    simpa using this
  -- so the transforms converge everywhere
  have hhat : ∀ ξ, Tendsto (fun j => hat (h j) ξ) atTop (𝓝 (hat f ξ)) := fun ξ => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hL1
    rw [← Pi.sub_apply, ← hat_sub (hint j) hf]
    exact norm_hat_le _ ξ
  -- Fatou
  have hF : ∫⁻ ξ, ‖hat f ξ‖ₑ ^ p'.toReal ≤ eLpNorm f p volume ^ p'.toReal := by
    calc ∫⁻ ξ, ‖hat f ξ‖ₑ ^ p'.toReal
        = ∫⁻ ξ, liminf (fun j => ‖hat (h j) ξ‖ₑ ^ p'.toReal) atTop := by
          refine lintegral_congr fun ξ => (Tendsto.liminf_eq ?_).symm
          exact ((ENNReal.continuous_rpow_const.tendsto _).comp (hhat ξ).eNorm)
      _ ≤ liminf (fun j => ∫⁻ ξ, ‖hat (h j) ξ‖ₑ ^ p'.toReal) atTop :=
          lintegral_liminf_le fun j => (hat_continuous (hint j)).measurable.eNorm.pow_const _
      _ ≤ liminf (fun _ : ℕ => eLpNorm f p volume ^ p'.toReal) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
          have h1 := (simple_bound (p := p) (p' := p') hp1 hp2 (hmem j)).trans
            (eLpNorm_mono (hint j).aestronglyMeasurable (hle j))
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp't
            (hat_continuous (hint j)).aestronglyMeasurable] at h1
          have h2 := ENNReal.rpow_le_rpow h1 hs0.le
          rwa [← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one] at h2
      _ = _ := liminf_const _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp't (hat_continuous hf).aestronglyMeasurable]
  calc _ ≤ (eLpNorm f p volume ^ p'.toReal) ^ (1 / p'.toReal) :=
        ENNReal.rpow_le_rpow hF (by positivity)
    _ = _ := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one]

end Arche.Lessons.Interpolation.HausdorffYoung

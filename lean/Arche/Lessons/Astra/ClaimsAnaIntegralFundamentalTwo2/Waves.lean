import Arche.Lessons.SecondProofs.LebesgueCriterion

namespace Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo2.Waves

open MeasureTheory Filter Topology Set Real

noncomputable section

def wave (n : ℕ) (x : ℝ) := x ^ 2 * sin (1 / x ^ n)

private theorem origin (n : ℕ) : HasDerivAt (wave n) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)
      (a := (0 : ℝ)))).abs
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) ht
  rw [slope_def_field, Real.norm_eq_abs]
  by_cases h : t = 0
  · simp [h]
  have e : (wave n t - wave n 0) / (t - 0) = t * sin (1 / t ^ n) := by
    simp only [wave, sub_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    field_simp
  rw [e, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

private theorem near (δ : ℝ) (hd : 0 < δ) :
    ∃ y : ℝ, 0 < y ∧ y < δ ∧ sin (1 / y) = 0 ∧ cos (1 / y) = 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / δ) / (2 * π))
  have he := (div_lt_iff₀ (by positivity : 0 < 2 * π)).mp hn
  have hp : 0 < (n : ℝ) * (2 * π) := lt_trans (by positivity) he
  refine ⟨1 / (n * (2 * π)), by positivity, (div_lt_iff₀ hp).mpr ?_, ?_, ?_⟩
  · nlinarith [(div_lt_iff₀ hd).mp he]
  · rw [one_div, one_div, inv_inv]
    have h := sin_sq_add_cos_sq (n * (2 * π))
    rw [cos_nat_mul_two_pi] at h
    nlinarith
  · rw [one_div, one_div, inv_inv, cos_nat_mul_two_pi]

private theorem first (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (wave 1) (2 * x * sin (1 / x) - cos (1 / x)) x := by
  unfold wave
  convert ((hasDerivAt_id' x).pow 2).mul (((hasDerivAt_id' x).inv hx).sin) using 1
  · funext t; simp [one_div]
  · simp [one_div]; field_simp; ring

private theorem second (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt (wave 2) (2 * x * sin (1 / x ^ 2) - 2 / x * cos (1 / x ^ 2)) x := by
  have h := (hasDerivAt_id' x).pow 2
  unfold wave
  convert h.mul ((h.inv (pow_ne_zero 2 hx)).sin) using 1
  · funext t; simp [one_div]
  · simp [one_div]; field_simp; ring

theorem waveFacts :
    wave 1 0 = 0 ∧
    (∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (wave 1) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, |deriv (wave 1) x| ≤ 3) ∧
    (∀ x : ℝ, x ≠ 0 → ContinuousAt (deriv (wave 1)) x) ∧
    volume ({0} : Set ℝ) = 0 ∧
    IntervalIntegrable (deriv (wave 1)) volume 0 1 ∧
    ¬ ContinuousWithinAt (deriv (wave 1)) (Icc 0 1) 0 := by
  have hb : ∀ x ∈ Icc (0 : ℝ) 1, |deriv (wave 1) x| ≤ 3 := by
    intro x hx
    by_cases h : x = 0
    · rw [h, (origin 1).deriv]; norm_num
    rw [(first x h).deriv]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hx.1)]
    nlinarith [abs_sin_le_one (1 / x), abs_cos_le_one (1 / x), hx.1, hx.2]
  have hc : ∀ x : ℝ, x ≠ 0 → ContinuousAt (deriv (wave 1)) x := by
    intro x hx
    have he : deriv (wave 1) =ᶠ[𝓝 x] fun t => 2 * t * sin (1 / t) - cos (1 / t) :=
      (eventually_ne_nhds hx).mono fun t ht => (first t ht).deriv
    exact (show ContinuousAt (fun t => 2 * t * sin (1 / t) - cos (1 / t)) x by
      fun_prop).congr he.symm
  refine ⟨by simp [wave], ?_, hb, hc, measure_singleton _, ?_, ?_⟩
  · intro x _
    by_cases h : x = 0
    · subst x; exact (origin 1).differentiableAt
    exact (first x h).differentiableAt
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
    apply Integrable.mono' (integrableOn_const (C := (3 : ℝ)) (s := Icc (0 : ℝ) 1)
      (μ := volume))
    · exact (measurable_deriv _).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      simpa using hb x hx
  · intro h
    obtain ⟨δ, hd, H⟩ := Metric.continuousWithinAt_iff.mp h 1 one_pos
    obtain ⟨x, hx, hlt, hs, hc'⟩ := near (min δ 1) (by positivity)
    obtain ⟨h1, h2⟩ := lt_min_iff.mp hlt
    have bad := H (x := x) ⟨hx.le, h2.le⟩ (by simpa [Real.dist_eq, abs_of_pos hx] using h1)
    rw [(first x hx.ne').deriv, (origin 1).deriv, hs, hc'] at bad
    norm_num [Real.dist_eq] at bad

def step (x : ℝ) : ℝ := if x < 1 then 0 else 1

theorem bench :
    ((∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt step 0 x) ∧ step 1 - step 0 = 1) ∧
    (wave 2 0 = 0 ∧ (∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (wave 2) x) ∧
      (∀ M : ℝ, ∃ x ∈ Ioo (0 : ℝ) 1, M < |deriv (wave 2) x|) ∧
      wave 2 1 - wave 2 0 = sin 1) := by
  refine ⟨⟨?_, by norm_num [step]⟩, by simp [wave], ?_, ?_, by norm_num [wave]⟩
  · intro x hx
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx.2] with t ht
    exact ite_eq_left ht
  · intro x _
    by_cases h : x = 0
    · subst x; exact (origin 2).differentiableAt
    exact (second x h).differentiableAt
  · intro M
    obtain ⟨y, hy, hlt, hs, hc⟩ := near ((min 1 (1 / (|M| + 1))) ^ 2) (by positivity)
    have hp := Real.sqrt_pos_of_pos hy
    obtain ⟨h1, h2⟩ := lt_min_iff.mp ((Real.sqrt_lt hy.le (by positivity)).mpr hlt)
    refine ⟨√y, ⟨hp, h1⟩, ?_⟩
    rw [(second _ hp.ne').deriv, Real.sq_sqrt hy.le, hs, hc, mul_zero, mul_one,
      zero_sub, abs_neg, abs_of_pos (by positivity : 0 < 2 / √y)]
    apply (lt_div_iff₀ hp).mpr
    nlinarith [(lt_div_iff₀ (by positivity : 0 < |M| + 1)).mp h2, le_abs_self M]

open Arche.Lessons.SecondProofs.LebesgueCriterion

theorem discontinuous :
    wave 1 0 = 0 ∧
    (∀ x ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (wave 1) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, |deriv (wave 1) x| ≤ 3) ∧
    Arche.Lessons.RiemannIntegral.Defs.Integrable (deriv (wave 1)) 0 1 ∧
    IntervalIntegrable (deriv (wave 1)) volume 0 1 ∧
    ¬ ContinuousWithinAt (deriv (wave 1)) (Icc 0 1) 0 := by
  obtain ⟨hz,hd,hb,hc,_,hi,hn⟩ := waveFacts
  refine ⟨hz,hd,hb,backward zero_lt_one ⟨3,hb⟩ ?_,hi,hn⟩
  intro η hη
  refine ⟨Unit, inferInstance, fun _ => -η/2, fun _ => η/2, fun _ => by linarith,
    ?_, (hasSum_fintype _).summable, ?_⟩
  · rintro x ⟨_,h⟩
    have hx : x = 0 := by
      by_contra ne
      exact h (hc x ne).continuousWithinAt
    exact mem_iUnion.mpr ⟨(), by constructor <;> linarith⟩
  · simp [tsum_fintype]
    linarith

end

end Arche.Lessons.Astra.ClaimsAnaIntegralFundamentalTwo2.Waves

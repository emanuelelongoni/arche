import Arche.Lessons.Distributions.Shared
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
open Set Filter TopologicalSpace MeasureTheory Metric
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared
namespace Arche.Lessons.Distributions.Mollifier

/-!
# Averages over small balls

For a test function `ρ` with integral `1` that is `0` for `|x| ≥ 1`, the functions
`ρ_ε(x) = ε⁻ⁿ ρ(x/ε)` and the averages `∫ h(y) ρ_ε(x - y) dy`.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `ρ_ε(x) = ε⁻ⁿ ρ(x/ε)`. -/
noncomputable def scale (ρ : E → ℂ) (ε : ℝ) : E → ℂ := fun x => ((ε ^ Module.finrank ℝ E)⁻¹ : ℝ) * ρ (ε⁻¹ • x)

lemma scale_smooth {ρ : E → ℂ} (h : ContDiff ℝ ∞ ρ) (ε : ℝ) : ContDiff ℝ ∞ (scale ρ ε) :=
  contDiff_const.mul (h.comp (contDiff_const_smul _))

lemma scale_zero {ρ : E → ℂ} (h : ∀ x, 1 ≤ ‖x‖ → ρ x = 0) {ε : ℝ} (hε : 0 < ε) {x : E}
    (hx : ε ≤ ‖x‖) : scale ρ ε x = 0 := by
  rw [scale, h, mul_zero]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le, ← div_eq_inv_mul]
  exact (one_le_div hε).2 hx

/-- The dimension is the number of the directions. -/
lemma finrank_eq {n : ℕ} [Coord n E] : Module.finrank ℝ E = n := by
  simpa using Module.finrank_eq_card_basis (Coord.basis (E := E))

variable [FiniteDimensional ℝ E]

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- There is a test function `ρ ≥ 0` with integral `1`, `ρ(-x) = ρ(x)` and `ρ(x) = 0` for
`|x| ≥ 1`. -/
theorem exists_rho : ∃ r : E → ℝ, (∀ x, 0 ≤ r x) ∧ (∀ x, r (-x) = r x) ∧
    ContDiff ℝ ∞ (fun x => (r x : ℂ)) ∧ (∀ x, 1 ≤ ‖x‖ → (r x : ℂ) = 0) ∧ ∫ x, (r x : ℂ) = 1 := by
  let b : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨b.normed volume, b.nonneg_normed, b.normed_neg, ?_, fun x hx => ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  · have : x ∉ Function.support (b.normed volume) := by
      rw [b.support_normed_eq]; simpa using hx
    simpa using this
  · rw [integral_complex_ofReal, b.integral_normed]; simp

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
lemma compact_of_zero {ρ : E → ℂ} (h : ∀ x, 1 ≤ ‖x‖ → ρ x = 0) : HasCompactSupport ρ :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) fun x hx => h x (by
    simp at hx; exact hx.le)

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
lemma scale_compact {ρ : E → ℂ} (h : ∀ x, 1 ≤ ‖x‖ → ρ x = 0) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (scale ρ ε) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E) ε) fun x hx =>
    scale_zero h hε (by simp at hx; exact hx.le)

lemma scale_integrable {ρ : E → ℂ} (hs : ContDiff ℝ ∞ ρ) (h : ∀ x, 1 ≤ ‖x‖ → ρ x = 0) {ε : ℝ}
    (hε : 0 < ε) : Integrable (scale ρ ε) :=
  (scale_smooth hs ε).continuous.integrable_of_hasCompactSupport (scale_compact h hε)

lemma integral_scale (ρ : E → ℂ) {ε : ℝ} (hε : 0 < ε) : ∫ x, scale ρ ε x = ∫ x, ρ x := by
  unfold scale
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume ρ hε.le,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity)]
  simp

lemma integral_norm_scale (ρ : E → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, ‖scale ρ ε x‖ = ∫ x, ‖ρ x‖ := by
  unfold scale
  simp only [norm_mul]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖ρ x‖) hε.le,
    smul_eq_mul, ← mul_assoc, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (by positivity), one_mul]

/-- In each nonempty open set there is a test function with integral `1`. -/
theorem exists_test_one {n : ℕ} [Coord n E] {U : Opens E} (hU : (U : Set E).Nonempty) :
    ∃ ρ : Test U, ∫ x, ρ x = 1 := by
  obtain ⟨r, -, -, hs, hz, h1⟩ := exists_rho (E := E)
  obtain ⟨a, ha⟩ := hU
  obtain ⟨ε, hε, hb⟩ := nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds ha)
  refine ⟨mkTest (fun x => scale (fun x => (r x : ℂ)) ε (x - a))
    ((scale_smooth hs ε).comp (contDiff_id.sub contDiff_const)).contDiffOn (closedBall a ε)
    (isCompact_closedBall a ε) hb fun x hx => scale_zero hz hε ?_, ?_⟩
  · rw [mem_closedBall, dist_eq_norm, not_le] at hx; exact hx.le
  · change ∫ x, scale (fun x => (r x : ℂ)) ε (x - a) = 1
    rw [integral_sub_right_eq_self (scale (fun x => (r x : ℂ)) ε) a, integral_scale _ hε, h1]

/-- The average `(h * ρ_ε)(x) = ∫ h(y) ρ_ε(x - y) dy`. -/
noncomputable def avg (ρ : E → ℂ) (ε : ℝ) (h : E → ℂ) (x : E) : ℂ := ∫ y, h y * scale ρ ε (x - y)

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
lemma avg_eq_convolution (ρ : E → ℂ) (ε : ℝ) (h : E → ℂ) :
    avg ρ ε h = convolution h (scale ρ ε) (ContinuousLinearMap.mul ℝ ℂ) volume := rfl

/-- If `k` differs from `k(x)` by at most `κ` in the ball with the radius `ε` around `x`, then the
average at `x` differs from `k(x)` by at most `κ ∫|ρ|`. -/
lemma avg_sub_le {ρ : E → ℂ} (hs : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 1 ≤ ‖x‖ → ρ x = 0)
    (h1 : ∫ x, ρ x = 1) {ε : ℝ} (hε : 0 < ε) {k : E → ℂ} {x : E}
    (hk : Integrable fun y => k y * scale ρ ε (x - y)) {κ : ℝ}
    (hκ : ∀ y, ‖x - y‖ < ε → ‖k y - k x‖ ≤ κ) : ‖avg ρ ε k x - k x‖ ≤ κ * ∫ y, ‖ρ y‖ := by
  have hi : Integrable fun y => scale ρ ε (x - y) := (scale_integrable hs h0 hε).comp_sub_left x
  have e1 : k x = ∫ y, k x * scale ρ ε (x - y) := by
    rw [integral_const_mul, integral_sub_left_eq_self (scale ρ ε) volume x, integral_scale ρ hε,
      h1, mul_one]
  have e2 : avg ρ ε k x - k x = ∫ y, (k y - k x) * scale ρ ε (x - y) := by
    conv_lhs => rw [e1]
    rw [avg, ← integral_sub hk (hi.const_mul _)]
    congr 1; ext y; ring
  rw [e2, ← integral_norm_scale ρ hε, ← integral_sub_left_eq_self (fun y => ‖scale ρ ε y‖) volume x,
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.norm.const_mul κ) (.of_forall fun y => ?_)
  rw [norm_mul]
  rcases lt_or_ge ‖x - y‖ ε with h | h
  · exact mul_le_mul_of_nonneg_right (hκ y h) (norm_nonneg _)
  · simp [scale_zero h0 hε h]

lemma avg_integrable {ρ : E → ℂ} (hs : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 1 ≤ ‖x‖ → ρ x = 0)
    {ε : ℝ} (hε : 0 < ε) {u : E → ℂ} (hu : Integrable u) : Integrable (avg ρ ε u) := by
  rw [avg_eq_convolution]; exact hu.integrable_convolution _ (scale_integrable hs h0 hε)

/-- Averages do not enlarge the integral of the absolute value by more than the factor `∫|ρ|`. -/
lemma integral_norm_avg_le {ρ : E → ℂ} (hs : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 1 ≤ ‖x‖ → ρ x = 0)
    {ε : ℝ} (hε : 0 < ε) {u : E → ℂ} (hu : Integrable u) :
    ∫ x, ‖avg ρ ε u x‖ ≤ (∫ x, ‖u x‖) * ∫ x, ‖ρ x‖ := by
  have hi := scale_integrable hs h0 hε
  rw [← integral_norm_scale ρ hε]
  have key := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hu.norm hi.norm
    (μ := volume) (ν := volume)
  simp only [ContinuousLinearMap.mul_apply'] at key
  rw [← key]
  refine integral_mono (avg_integrable hs h0 hε hu).norm
    (hu.norm.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hi.norm) fun x => ?_
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp [convolution]

omit [(volume : Measure E).IsAddHaarMeasure] in
lemma integrable_mul_scale {ρ : E → ℂ} (hs : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 1 ≤ ‖x‖ → ρ x = 0)
    {ε : ℝ} (hε : 0 < ε) {u : E → ℂ} (hu : Integrable u) (x : E) :
    Integrable fun y => u y * scale ρ ε (x - y) := by
  obtain ⟨C, hC⟩ := (scale_compact h0 hε).exists_bound_of_continuous (scale_smooth hs ε).continuous
  have hc : Continuous fun y => scale ρ ε (x - y) :=
    (scale_smooth hs ε).continuous.comp (continuous_const.sub continuous_id)
  exact hu.mul_bdd (c := C) hc.aestronglyMeasurable (.of_forall fun y => hC _)

/-- The averages of a continuous function with compact support converge to it in the mean. -/
lemma tendsto_continuous {ρ : E → ℂ} (hs : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 1 ≤ ‖x‖ → ρ x = 0)
    (h1 : ∫ x, ρ x = 1) {k : E → ℂ} (hk : Continuous k) (hc : HasCompactSupport k) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫ x, ‖avg ρ ε k x - k x‖ ≤ η := by
  let L := cthickening 1 (tsupport k)
  have hL : IsCompact L := hc.cthickening
  let M := ∫ x, ‖ρ x‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  let V := (volume : Measure E).real L
  have hV : 0 ≤ V := measureReal_nonneg
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (hc.uniformContinuous_of_continuous hk)
    (η / (M * V + 1)) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with ε hε
  have hε0 := hε.1
  have hki : Integrable k := hk.integrable_of_hasCompactSupport hc
  have pt (x : E) : ‖avg ρ ε k x - k x‖ ≤ η / (M * V + 1) * M :=
    avg_sub_le hs h0 h1 hε0 (integrable_mul_scale hs h0 hε0 hki x) fun y hy => by
      rw [← dist_eq_norm]
      exact (hu (by rw [dist_comm, dist_eq_norm]; exact hy.trans (hε.2.trans_le (min_le_left _ _)))).le
  have off (x : E) (hx : x ∉ L) : ‖avg ρ ε k x - k x‖ = 0 := by
    have hz (y : E) (hy : ‖x - y‖ < 1) : k y = 0 := by
      by_contra H
      exact hx (mem_cthickening_of_dist_le x y 1 _ (subset_tsupport _ H)
        (by rw [dist_eq_norm]; exact hy.le))
    have hx0 : k x = 0 := hz x (by simp)
    rw [hx0, sub_zero, norm_eq_zero]
    refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
    rcases lt_or_ge ‖x - y‖ 1 with h | h
    · simp [hz y h]
    · simp [scale_zero h0 hε0 ((hε.2.trans_le (min_le_right _ _)).le.trans h)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero off]
  refine (setIntegral_mono_on ((avg_integrable hs h0 hε0 hki).sub hki).norm.integrableOn
    (integrableOn_const hL.measure_lt_top.ne) hL.measurableSet fun x _ => pt x).trans ?_
  rw [setIntegral_const, smul_eq_mul]
  calc V * (η / (M * V + 1) * M) = η * ((M * V) / (M * V + 1)) := by ring
    _ ≤ η * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one (by positivity)).2 (by linarith)) hη.le
    _ = η := mul_one _

/-- The averages of an integrable function converge to it in the mean, because the continuous
functions with compact support are dense for the integral of the absolute value. -/
theorem tendsto_mean {ρ : E → ℂ} (hs : ContDiff ℝ ∞ ρ) (h0 : ∀ x, 1 ≤ ‖x‖ → ρ x = 0)
    (h1 : ∫ x, ρ x = 1) {h : E → ℂ} (hh : Integrable h) :
    Tendsto (fun ε => ∫ x, ‖avg ρ ε h x - h x‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  let M := ∫ x, ‖ρ x‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  let θ := η / (M + 3)
  have hθ : 0 < θ := by positivity
  obtain ⟨k, hkc, hk, hcont, hki⟩ := hh.exists_hasCompactSupport_integral_sub_le hθ
  filter_upwards [tendsto_continuous hs h0 h1 hcont hkc hθ, self_mem_nhdsWithin] with ε hε hε0
  have hε0 : 0 < ε := hε0
  rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hu := hh.sub hki
  have i1 := (avg_integrable hs h0 hε0 hu).norm
  have i2 : Integrable fun x => ‖avg ρ ε k x - k x‖ :=
    ((avg_integrable hs h0 hε0 hki).sub hki).norm
  have split (x : E) : ‖avg ρ ε h x - h x‖ ≤
      ‖avg ρ ε (h - k) x‖ + ‖avg ρ ε k x - k x‖ + ‖h x - k x‖ := by
    have : avg ρ ε h x = avg ρ ε (h - k) x + avg ρ ε k x := by
      unfold avg
      rw [← integral_add (integrable_mul_scale hs h0 hε0 hu x) (integrable_mul_scale hs h0 hε0 hki x)]
      congr 1; ext y; simp; ring
    rw [this, norm_sub_rev (h x)]
    refine le_trans (le_of_eq ?_) (norm_add₃_le)
    congr 1; ring
  calc ∫ x, ‖avg ρ ε h x - h x‖
      ≤ ∫ x, (‖avg ρ ε (h - k) x‖ + ‖avg ρ ε k x - k x‖ + ‖h x - k x‖) :=
        integral_mono ((avg_integrable hs h0 hε0 hh).sub hh).norm ((i1.add i2).add hu.norm) split
    _ = (∫ x, ‖avg ρ ε (h - k) x‖) + (∫ x, ‖avg ρ ε k x - k x‖) + ∫ x, ‖h x - k x‖ := by
        rw [← integral_add i1 i2]
        exact integral_add (i1.add i2) hu.norm
    _ ≤ θ * M + θ + θ := by
        refine add_le_add (add_le_add ((integral_norm_avg_le hs h0 hε0 hu).trans ?_) hε) hk
        exact mul_le_mul_of_nonneg_right hk hM
    _ < η := by
        have : θ * (M + 3) = η := div_mul_cancel₀ _ (by positivity)
        nlinarith

end Arche.Lessons.Distributions.Mollifier

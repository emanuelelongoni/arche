import Arche.Lessons.Brownian.Midpoints
import Arche.Lessons.Brownian.Interpolation
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-! Brownian motion on `[0,1]`: steps 2 and 3 of `prob.brownian.construction.proof`. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.UnitInterval
open GaussianVectors Gaussian Midpoints Interpolation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ × ℕ → Ω → ℝ}

/-! ### Step 2: uniform convergence -/

/-- `F_n` agrees with `B` at the multiples of `2⁻ⁿ` and is linear between them. -/
noncomputable def F (Z : ℕ × ℕ → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  interp (fun j => W Z n j ω) (2 ^ n) (2 ^ n * t)

theorem measurable_F (h : Normals Z P) (n : ℕ) (t : ℝ≥0) : Measurable (F Z n t) := by
  have := measurable_W h n
  unfold F interp
  fun_prop

omit [MeasurableSpace Ω] in
theorem continuous_F (n : ℕ) (ω : Ω) : Continuous fun t => F Z n t ω :=
  (continuous_interp _ _).comp (continuous_const.mul continuous_id)

theorem pow_mul_le {t : ℝ≥0} (ht : t ≤ 1) (n : ℕ) : 2 ^ n * t ≤ ((2 ^ n : ℕ) : ℝ≥0) := by
  push_cast
  exact mul_le_of_le_one_right zero_le ht

omit [MeasurableSpace Ω] in
/-- `|F_{n+1} - F_n| ≤ √(h/2) max |Z_d|` over the new points `d`, where `h = 2⁻⁽ⁿ⁺¹⁾`. -/
theorem F_step (n : ℕ) (ω : Ω) {M : ℝ} (hM : ∀ j < 2 ^ n, |Z (n + 1, j) ω| ≤ M) {t : ℝ≥0}
    (ht : t ≤ 1) : |F Z (n + 1) t ω - F Z n t ω| ≤ √((1 / 2) ^ (n + 1) / 2) * M := by
  have := refine_midpoints (a := fun j => W Z n j ω) (b := fun j => W Z (n + 1) j ω)
    (e := fun j => √((1 / 2) ^ (n + 1) / 2) * Z (n + 1, j) ω) (N := 2 ^ n) (by positivity)
    (fun j => by rw [W_even]) (fun j => by rw [W_odd]; rfl)
    (M := √((1 / 2) ^ (n + 1) / 2) * M) (fun j hj => by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hM j hj) (Real.sqrt_nonneg _)) (pow_mul_le ht n)
  rw [F, F, pow_succ' 2 n, pow_succ' 2 n, mul_assoc]
  exact this

/-- `P(|Z| ≥ r) ≤ 2 exp(-r²/2)` for a standard normal `Z`. -/
theorem tail (h : Normals Z P) (d : ℕ × ℕ) {r : ℝ} (hr : 0 ≤ r) :
    P {ω | r ≤ |Z d ω|} ≤ ENNReal.ofReal (2 * Real.exp (-r ^ 2 / 2)) := by
  have := h.independent.isProbabilityMeasure
  have sg : HasSubgaussianMGF (Z d) 1 P := by
    rw [← HasSubgaussianMGF.id_map_iff (h.measurable d).aemeasurable, h.law]
    exact ⟨fun t => integrable_exp_mul_gaussianReal t, fun t => by simp [mgf_id_gaussianReal]⟩
  have h1 := sg.measure_ge_le hr
  have h2 := sg.neg.measure_ge_le hr
  have sub : {ω | r ≤ |Z d ω|} ⊆ {ω | r ≤ Z d ω} ∪ {ω | r ≤ (-Z d) ω} := fun ω hω => by
    rcases le_abs.1 (show r ≤ |Z d ω| from hω) with h | h
    · exact .inl h
    · exact .inr h
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
  calc P.real {ω | r ≤ |Z d ω|} ≤ P.real {ω | r ≤ Z d ω} + P.real {ω | r ≤ (-Z d) ω} :=
        (measureReal_mono sub).trans (measureReal_union_le _ _)
    _ ≤ _ := by simp only [NNReal.coe_one, mul_one] at h1 h2; linarith

/-- By the lemma of Borel and Cantelli, almost surely `|Z_d| < 2√n` for all new points `d` of level
`n`, for all large `n`. -/
theorem errors_small (h : Normals Z P) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ j < 2 ^ n, |Z (n + 1, j) ω| ≤ 2 * √((n : ℝ) + 1) := by
  have bound (n : ℕ) : P (⋃ j ∈ Finset.range (2 ^ n), {ω | 2 * √((n : ℝ) + 1) ≤ |Z (n + 1, j) ω|}) ≤
      ENNReal.ofReal ((1 / 2) ^ n) := by
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun j _ =>
      tail h (n + 1, j) (by positivity)).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : -(2 * √((n : ℝ) + 1)) ^ 2 / 2 = ((n + 1 : ℕ) : ℝ) * (-2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
    have e2 : Real.exp (-2) ≤ 1 / 4 := by
      rw [Real.exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have := Real.add_one_le_exp (1 : ℝ)
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith
    rw [e1, Real.exp_natCast_mul]
    calc ((2 ^ n : ℕ) : ℝ) * (2 * Real.exp (-2) ^ (n + 1)) ≤
        ((2 ^ n : ℕ) : ℝ) * (2 * (1 / 4) ^ (n + 1)) := by
          gcongr
      _ = 1 / 2 * (1 / 2) ^ n := by
          push_cast
          rw [show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow, pow_succ, one_div, inv_pow]
          field_simp
      _ ≤ (1 / 2) ^ n := by
          have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
          linarith
  have sum : ∑' n : ℕ, P (⋃ j ∈ Finset.range (2 ^ n),
      {ω | 2 * √((n : ℝ) + 1) ≤ |Z (n + 1, j) ω|}) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum bound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem sum] with ω hω
  refine hω.mono fun n hn j hj => ?_
  by_contra! hc
  exact hn (Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, hc.le⟩)

/-- The bounds for `|F_{n+1} - F_n|`. -/
noncomputable def err (n : ℕ) : ℝ := √((1 / 2) ^ (n + 1) / 2) * (2 * √((n : ℝ) + 1))

theorem summable_err : Summable err := by
  have r1 : √(1 / 2 : ℝ) < 1 := by
    rw [Real.sqrt_lt' one_pos]; norm_num
  have s1 := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := √(1 / 2 : ℝ))
    (by rwa [Real.norm_of_nonneg (Real.sqrt_nonneg _)])).add
    (summable_geometric_of_lt_one (Real.sqrt_nonneg _) r1)
  refine Summable.of_nonneg_of_le (fun n => by unfold err; positivity) (fun n => ?_) (s1.mul_left 2)
  have e1 : √((1 / 2 : ℝ) ^ (n + 1) / 2) ≤ √(1 / 2) ^ n := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [← pow_mul, mul_comm n, pow_mul, Real.sq_sqrt (by norm_num)]
    have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
    rw [pow_succ]; linarith
  have e2 : √((n : ℝ) + 1) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [n.cast_nonneg (α := ℝ)]⟩
  calc err n ≤ √(1 / 2) ^ n * (2 * (n + 1)) := by unfold err; gcongr
    _ = _ := by rw [pow_one]; ring

/-- The limit of the functions `F_n`. -/
noncomputable def B (Z : ℕ × ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := limsup (fun n => F Z n t ω) atTop

theorem measurable_B (h : Normals Z P) (t : ℝ≥0) : Measurable (B Z t) :=
  Measurable.limsup fun n => measurable_F h n t

/-- Step 2: almost surely the `F_n` converge uniformly on `[0,1]`. -/
theorem uniform (h : Normals Z P) :
    ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n t => F Z n t ω) (fun t => B Z t ω) atTop (Set.Iic 1) := by
  filter_upwards [errors_small h] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  have step (t : ℝ≥0) (ht : t ≤ 1) (n : ℕ) :
      dist (F Z (n + N) t ω) (F Z (n.succ + N) t ω) ≤ err (n + N) := by
    rw [dist_comm, Real.dist_eq, Nat.succ_add]
    exact F_step (n + N) ω (hN _ (Nat.le_add_left _ _)) ht
  have sm := (summable_nat_add_iff N).2 summable_err
  have lim (t : ℝ≥0) (ht : t ≤ 1) : Tendsto (fun n => F Z (n + N) t ω) atTop (𝓝 (B Z t ω)) := by
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_dist_le_of_summable _ (step t ht) sm)
    rwa [B, ((tendsto_add_atTop_iff_nat (f := fun n => F Z n t ω) N).1 hx).limsup_eq]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have rest := tendsto_sum_nat_add fun n => err (n + N)
  obtain ⟨m, hm⟩ := eventually_atTop.1 (rest.eventually (gt_mem_nhds hε))
  refine eventually_atTop.2 ⟨m + N, fun n hn t ht => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + N := ⟨n - N, by omega⟩
  have := dist_le_tsum_of_dist_le_of_tendsto _ (step t ht) sm (lim t ht) k
  rw [dist_comm]
  refine this.trans_lt ?_
  simpa only [add_comm k] using hm k (by omega)

theorem continuousOn_B (h : Normals Z P) :
    ∀ᵐ ω ∂P, ContinuousOn (fun t => B Z t ω) (Set.Iic 1) := by
  filter_upwards [uniform h] with ω hω
  exact hω.continuousOn (.of_forall fun n => (continuous_F n ω).continuousOn)

/-! ### Step 3: all times -/

omit [MeasurableSpace Ω] in
/-- At the dyadic times the limit has the values of step 1. -/
theorem B_dyadic {n j : ℕ} (hj : j ≤ 2 ^ n) : B Z (j / 2 ^ n) = W Z n j := by
  ext ω
  have : Tendsto (fun m => F Z m (j / 2 ^ n) ω) atTop (𝓝 (W Z n j ω)) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨n, fun m hm => ?_⟩)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have e : (2 : ℝ≥0) ^ (n + k) * (j / 2 ^ n) = ((2 ^ k * j : ℕ) : ℝ≥0) := by
      push_cast
      field_simp
      ring
    change _ = interp (fun i => W Z (n + k) i ω) (2 ^ (n + k)) (2 ^ (n + k) * (j / 2 ^ n))
    rw [e, interp_nat _ (by rw [pow_add, mul_comm]; gcongr), W_refine]
  rw [B, this.limsup_eq]

/-- `E(B_s B_t) = min(s, t)` for dyadic times. -/
theorem dyadic_cov (h : Normals Z P) {n m i j : ℕ} (hi : i ≤ 2 ^ n) (hj : j ≤ 2 ^ m) :
    ∫ ω, B Z (i / 2 ^ n) ω * B Z (j / 2 ^ m) ω ∂P =
      (min (i / 2 ^ n : ℝ≥0) (j / 2 ^ m) : ℝ≥0) := by
  rw [B_dyadic hi, B_dyadic hj, ← W_refine n m i, ← W_refine m n j, add_comm m n,
    W_cov h _ (by rw [pow_add, mul_comm]; gcongr) (by rw [pow_add]; gcongr)]
  have e1 : (i / 2 ^ n : ℝ≥0) = (2 ^ m * i : ℕ) * (1 / 2) ^ (n + m) := by
    push_cast; rw [pow_add]; simp only [one_div, inv_pow]; field_simp
  have e2 : (j / 2 ^ m : ℝ≥0) = (2 ^ n * j : ℕ) * (1 / 2) ^ (n + m) := by
    push_cast; rw [pow_add]; simp only [one_div, inv_pow]; field_simp
  rw [e1, e2, ← min_mul]
  push_cast
  rfl

/-- The dyadic times `t⁽ⁿ⁾ → t`. -/
noncomputable def near (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊2 ^ n * t⌋₊ : ℕ) / 2 ^ n

theorem floor_le {t : ℝ≥0} (ht : t ≤ 1) (n : ℕ) : ⌊2 ^ n * t⌋₊ ≤ 2 ^ n :=
  Nat.floor_le_of_le (pow_mul_le ht n)

theorem near_le (n : ℕ) (t : ℝ≥0) : near n t ≤ t := by
  rw [near, div_le_iff₀ (by positivity), mul_comm t]
  exact Nat.floor_le zero_le

theorem near_dist (n : ℕ) (t : ℝ≥0) : (t : ℝ) - near n t ≤ (1 / 2) ^ n := by
  have h1 := Nat.lt_floor_add_one (2 ^ n * t)
  have h2 : (t : ℝ) * 2 ^ n < ⌊2 ^ n * t⌋₊ + 1 := by rw [mul_comm]; exact_mod_cast h1
  have h3 : (0 : ℝ) < 2 ^ n := by positivity
  rw [near]
  push_cast
  rw [one_div, inv_pow, sub_le_iff_le_add, ← one_div, ← add_div, le_div_iff₀ h3]
  linarith

theorem tendsto_near (t : ℝ≥0) : Tendsto (fun n => near n t) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_sub (t : ℝ)
  rw [sub_zero] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
    (fun n => by have := near_dist n t; simp only; linarith)
    fun n => NNReal.coe_le_coe.2 (near_le n t)

theorem near_memLp (h : Normals Z P) {t : ℝ≥0} (ht : t ≤ 1) (n : ℕ) :
    MemLp (B Z (near n t)) 2 P := by
  rw [near, B_dyadic (floor_le ht n)]
  exact memLp_of_mem h (W_mem _ _)

/-- `E|B_s - B_t|² = |s - t|` for the dyadic times near `t`. -/
theorem near_square (h : Normals Z P) {t : ℝ≥0} (ht : t ≤ 1) {n m : ℕ} (hnm : n ≤ m) :
    ∫ ω, (B Z (near n t) ω - B Z (near m t) ω) ^ 2 ∂P ≤ (1 / 2) ^ n := by
  have l1 := near_memLp h ht n
  have l2 := near_memLp h ht m
  have i1 : Integrable (fun ω => B Z (near n t) ω * B Z (near n t) ω) P := l1.integrable_mul l1
  have i2 : Integrable (fun ω => 2 * (B Z (near n t) ω * B Z (near m t) ω)) P :=
    (l1.integrable_mul l2).const_mul 2
  have i3 : Integrable (fun ω => B Z (near m t) ω * B Z (near m t) ω) P := l2.integrable_mul l2
  have i4 : Integrable (fun ω => B Z (near n t) ω * B Z (near n t) ω -
    2 * (B Z (near n t) ω * B Z (near m t) ω)) P := i1.sub i2
  have e : ∫ ω, (B Z (near n t) ω - B Z (near m t) ω) ^ 2 ∂P =
      |(near n t : ℝ) - near m t| := by
    have : ∫ ω, (B Z (near n t) ω - B Z (near m t) ω) ^ 2 ∂P =
        ∫ ω, (B Z (near n t) ω * B Z (near n t) ω - 2 * (B Z (near n t) ω * B Z (near m t) ω) +
          B Z (near m t) ω * B Z (near m t) ω) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω => by simp only; ring)
    rw [this, integral_add i4 i3, integral_sub i1 i2, integral_const_mul]
    simp only [near]
    rw [dyadic_cov h (floor_le ht n) (floor_le ht n), dyadic_cov h (floor_le ht n) (floor_le ht m),
      dyadic_cov h (floor_le ht m) (floor_le ht m), min_self, min_self, NNReal.coe_min]
    rcases le_total ((⌊2 ^ n * t⌋₊ / 2 ^ n : ℝ≥0) : ℝ) (⌊2 ^ m * t⌋₊ / 2 ^ m : ℝ≥0) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  rw [e, abs_le]
  have a1 := near_dist n t
  have a2 := near_dist m t
  have a3 : (near n t : ℝ) ≤ t := NNReal.coe_le_coe.2 (near_le n t)
  have a4 : (near m t : ℝ) ≤ t := NNReal.coe_le_coe.2 (near_le m t)
  have a5 : (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm
  constructor <;> linarith

/-- The values at the dyadic times converge in mean square to the value at `t`. -/
theorem near_limit (h : Normals Z P) {t : ℝ≥0} (ht : t ≤ 1) :
    Tendsto (fun n => eLpNorm (B Z (near n t) - B Z t) 2 P) atTop (𝓝 0) := by
  refine tendsto_eLpNorm (fun n => ((measurable_B h _).sub (measurable_B h _)).aemeasurable) ?_
  have bound (n : ℕ) : ∫⁻ ω, ENNReal.ofReal ((B Z (near n t) - B Z t) ω ^ 2) ∂P ≤
      ENNReal.ofReal ((1 / 2) ^ n) := by
    have lim : ∀ᵐ ω ∂P, ENNReal.ofReal ((B Z (near n t) - B Z t) ω ^ 2) =
        liminf (fun m => ENNReal.ofReal ((B Z (near n t) ω - B Z (near m t) ω) ^ 2)) atTop := by
      filter_upwards [continuousOn_B h] with ω hω
      have : Tendsto (fun m => B Z (near m t) ω) atTop (𝓝 (B Z t ω)) :=
        (hω t ht).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨tendsto_near t, .of_forall fun m => (near_le m t).trans ht⟩)
      exact (ENNReal.tendsto_ofReal ((tendsto_const_nhds.sub this).pow 2)).liminf_eq.symm
    rw [lintegral_congr_ae lim]
    refine (lintegral_liminf_le fun m => (((measurable_B h _).sub
      (measurable_B h _)).pow_const 2).ennreal_ofReal).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently
      (eventually_atTop.2 ⟨n, fun m hm => ?_⟩))
    have l : MemLp (fun ω => B Z (near n t) ω - B Z (near m t) ω) 2 P :=
      (near_memLp h ht n).sub (near_memLp h ht m)
    change ∫⁻ ω, ENNReal.ofReal ((B Z (near n t) ω - B Z (near m t) ω) ^ 2) ∂P ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal l.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (near_square h ht hm)
  have lim : Tendsto (fun n : ℕ => ENNReal.ofReal ((1 / 2) ^ n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le) bound

/-- A Brownian motion on `[0,1]`: the vectors for times in `[0,1]` are Gaussian with the covariances
`min(s, t)`, and almost surely the paths are continuous on `[0,1]`. -/
structure IsBrownianOnUnit (B : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (B t)
  zero : ∀ ω, B 0 ω = 0
  continuous : ∀ᵐ ω ∂P, ContinuousOn (fun t => B t ω) (Set.Iic 1)
  gaussian : ∀ (m : ℕ) (t : Fin m → ℝ≥0), (∀ i, t i ≤ 1) →
    IsGaussianVector (fun ω i => B (t i) ω) P
  covariance : ∀ s t : ℝ≥0, s ≤ 1 → t ≤ 1 → ∫ ω, B s ω * B t ω ∂P = min s t

/-- Step 3: the limit is a Brownian motion on `[0,1]`. -/
theorem isBrownianOnUnit (h : Normals Z P) : IsBrownianOnUnit (B Z) P where
  measurable := measurable_B h
  zero ω := by
    have := B_dyadic (Z := Z) (n := 0) (j := 0) (by simp)
    rw [Nat.cast_zero, zero_div, W_zero] at this
    exact congrFun this ω
  continuous := continuousOn_B h
  gaussian m t ht := by
    refine limit_coords (X := fun n ω i => B Z (near n (t i)) ω) (fun n => ?_)
      (measurable_pi_iff.2 fun i => measurable_B h _).aemeasurable fun i => near_limit h (ht i)
    simp_rw [near, B_dyadic (floor_le (ht _) n)]
    exact gaussian_of_mem h fun i => W_mem n _
  covariance s t hs ht := by
    have l (t : ℝ≥0) (ht : t ≤ 1) := memLp_of_limit (near_memLp h ht) (near_limit h ht)
    refine tendsto_nhds_unique (tendsto_covariance (near_memLp h hs) (near_memLp h ht) (l s hs)
      (l t ht) (near_limit h hs) (near_limit h ht)) ?_
    have e (n : ℕ) : ∫ ω, B Z (near n s) ω * B Z (near n t) ω ∂P =
        (min (near n s) (near n t) : ℝ≥0) := dyadic_cov h (floor_le hs n) (floor_le ht n)
    simp_rw [e]
    exact (NNReal.tendsto_coe.2 ((tendsto_near s).min (tendsto_near t)))

end Arche.Lessons.Brownian.UnitInterval

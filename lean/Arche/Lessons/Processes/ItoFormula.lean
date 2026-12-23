import Arche.Lessons.Processes.ItoSquares
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
Certificate for `prob.processes.ito-formula.proof`: Itô's formula, by Taylor's formula on the
intervals of the partition of `[0, T]` into `n + 1` equal parts.
Steps 1 and 3 are in `ItoSquares`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Processes.ItoFormula
open Brownian.Shared Brownian.StoppingTimes SimpleIntegral ItoExtension ItoProcesses ItoSquares

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {f : ℝ → ℝ}

/-! ### Step 4: the remainder -/

omit [MeasurableSpace Ω] in
/-- `ω_n → 0` for each path. -/
theorem modulus_tendsto (hc : ∀ ω, Continuous fun t => B t ω) {g : ℝ → ℝ} (hg : Continuous g)
    (T : ℝ≥0) (ω : Ω) : Tendsto (fun n => modulus g B T n ω) atTop (𝓝 0) := by
  let φ : ℝ≥0 × ℝ≥0 → ℝ := fun p => osc g (B p.1 ω, B (p.1 + p.2) ω - B p.1 ω)
  have cφ : Continuous φ := (continuous_osc hg).comp
    (((hc ω).comp continuous_fst).prodMk (((hc ω).comp (continuous_fst.add continuous_snd)).sub
      ((hc ω).comp continuous_fst)))
  have K : IsCompact (Icc 0 T ×ˢ Icc 0 T : Set (ℝ≥0 × ℝ≥0)) := isCompact_Icc.prod isCompact_Icc
  have u := Metric.uniformContinuousOn_iff.1
    (K.uniformContinuousOn_of_continuous cφ.continuousOn)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, H⟩ := u ε hε
  have small : Tendsto (fun n : ℕ => (T : ℝ) * (1 / (n + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (small.eventually (gt_mem_nhds hδ))
  refine ⟨N, fun n hn => ?_⟩
  have nn : 0 ≤ modulus g B T n ω := (osc_nonneg hg _ _).trans
    (Finset.le_sup' (f := fun i => osc g (B (node T n i) ω, step B T n i ω))
      (Finset.mem_range.2 n.succ_pos))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg nn, modulus, Finset.sup'_lt_iff]
  intro i hi
  have hd : T / (n + 1) ≤ T := div_le_self zero_le (by simp)
  have := H (node T n i, T / (n + 1)) ⟨⟨zero_le, node_le (Finset.mem_range.1 hi).le⟩, zero_le, hd⟩
    (node T n i, 0) ⟨⟨zero_le, node_le (Finset.mem_range.1 hi).le⟩, zero_le, zero_le⟩ (by
      rw [Prod.dist_eq, dist_self, NNReal.dist_eq]
      refine max_lt hδ ?_
      have := hN n hn
      push_cast
      rwa [sub_zero, abs_of_nonneg (by positivity), div_eq_mul_one_div])
  simp only [φ, add_zero, sub_self, osc_zero, Real.dist_eq, sub_zero] at this
  rw [← node_succ] at this
  exact (le_abs_self _).trans_lt this

theorem measurable_modulus (h : IsBrownian B P) {g : ℝ → ℝ} (hg : Continuous g) (T : ℝ≥0) (n : ℕ) :
    Measurable (modulus g B T n) := by
  have : Measurable ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      fun i ω => osc g (B (node T n i) ω, step B T n i ω)) :=
    Finset.measurable_sup' _ fun i _ => (continuous_osc hg).measurable.comp
      ((h.measurable _).prodMk ((h.measurable _).sub (h.measurable _)))
  convert this using 1
  ext ω
  rw [Finset.sup'_apply]; rfl

/-- If `X_n → 0` in probability and `V_n ≥ 0` has the mean `T`, then `X_n V_n → 0` in
probability. -/
theorem product_tendsto [IsProbabilityMeasure P] {X V : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure P X atTop 0) (hX0 : ∀ n ω, 0 ≤ X n ω) (hV : ∀ n ω, 0 ≤ V n ω)
    (iV : ∀ n, Integrable (V n) P) {T : ℝ} (mV : ∀ n, ∫ ω, V n ω ∂P = T) :
    TendstoInMeasure P (fun n ω => X n ω * V n ω) atTop 0 := by
  have T0 : 0 ≤ T := mV 0 ▸ integral_nonneg (hV 0)
  rw [tendstoInMeasure_iff_measureReal_norm] at hX ⊢
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro η hη
  -- the bound `P(X_n ≥ ε/K) + T/K`
  obtain ⟨K, K0, hK⟩ : ∃ K : ℝ, 0 < K ∧ T / K < η / 2 :=
    ⟨2 * T / η + 1, by positivity, by rw [div_lt_iff₀ (by positivity)]; field_simp; linarith⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (hX (ε / K) (by positivity))) (η / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at h1 ⊢
  have h2 : P.real {ω | K ≤ V n ω} ≤ T / K := by
    rw [le_div_iff₀ K0, mul_comm, ← mV n]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hV n)) (iV n) K
  have sub : {ω | ε ≤ ‖X n ω * V n ω - (0 : Ω → ℝ) ω‖} ⊆
      {ω | ε / K ≤ ‖X n ω - (0 : Ω → ℝ) ω‖} ∪ {ω | K ≤ V n ω} := by
    intro ω hω
    simp only [mem_union, mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hX0 n ω), abs_of_nonneg (hV n ω)] at hω ⊢
    by_contra hh
    push Not at hh
    have : X n ω * V n ω < ε / K * K :=
      mul_lt_mul'' hh.1 hh.2 (hX0 n ω) (hV n ω)
    rw [div_mul_cancel₀ _ K0.ne'] at this
    linarith
  linarith [measureReal_mono (μ := P) sub, measureReal_union_le (μ := P)
    {ω | ε / K ≤ ‖X n ω - (0 : Ω → ℝ) ω‖} {ω | K ≤ V n ω}]

theorem add_tendsto {X Y : ℕ → Ω → ℝ} {x y : Ω → ℝ} (hX : TendstoInMeasure P X atTop x)
    (hY : TendstoInMeasure P Y atTop y) :
    TendstoInMeasure P (fun n ω => X n ω + Y n ω) atTop (fun ω => x ω + y ω) := by
  rw [tendstoInMeasure_iff_norm] at hX hY ⊢
  intro ε hε
  have := (hX (ε / 2) (by positivity)).add (hY (ε / 2) (by positivity))
  rw [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [mem_union, mem_ofPred_eq] at hω ⊢
  by_contra hh
  push Not at hh
  have := norm_add_le (X n ω - x ω) (Y n ω - y ω)
  rw [show X n ω - x ω + (Y n ω - y ω) = X n ω + Y n ω - (x ω + y ω) by ring] at this
  linarith

/-! ### Step 5: Riemann sums -/

/-- `∑ H_{t_i} T/n → ∫₀ᵀ H_t dt` for each path. -/
theorem riemann {H : ℝ≥0 → Ω → ℝ} (hT : 0 < T) (h : IsAdapted B P T H) (ω : Ω) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), H (node T n i) ω * (T / (n + 1))) atTop
      (𝓝 (∫ s in Ioc (0 : ℝ) T, H s.toNNReal ω)) := by
  have e (n : ℕ) : ∑ i ∈ Finset.range (n + 1), H (node T n i) ω * ((T : ℝ) / (n + 1)) =
      ∫ s in Ioc (0 : ℝ) T, (approx hT h n).fn (s, ω) := by
    simp only [Simple.fn]
    rw [integral_finsetSum _ fun i _ =>
      (integrable_const _).indicator measurableSet_Ioc, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = ∫ s in Ioc (0 : ℝ) T, (Ioc ((node T n i : ℝ≥0) : ℝ) (node T n (i + 1) : ℝ≥0)).indicator
      (fun _ => H (node T n i) ω) s
    have h1 : ((node T n i : ℝ≥0) : ℝ) ≤ (node T n (i + 1) : ℝ≥0) :=
      NNReal.coe_le_coe.2 (node_lt hT (Nat.lt_succ_self _)).le
    have h2 : ((node T n (i + 1) : ℝ≥0) : ℝ) ≤ T := NNReal.coe_le_coe.2 (node_le i.2)
    rw [setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (Ioc_subset_Ioc (NNReal.coe_nonneg _) h2), setIntegral_const,
      Real.volume_real_Ioc_of_le h1, node_succ, smul_eq_mul]
    push_cast; ring
  simp_rw [e]
  obtain ⟨C, hC⟩ := h.bdd
  refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_) (integrable_const _)
    (fun n => ?_) ?_
  · refine Measurable.aestronglyMeasurable ?_
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    exact Measurable.indicator (f := fun _ : ℝ => (approx hT h n).ξ i ω) measurable_const
      measurableSet_Ioc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨u, hu, -, e⟩ := approx_fn hT h n (z := (s, ω)) hs
    rw [e]; exact hC u hu ω
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact approx_tendsto hT h (z := (s, ω)) hs

theorem adapted_comp (hc : ∀ ω, Continuous fun t => B t ω) (T : ℝ≥0)
    {g : ℝ → ℝ} (hg : Continuous g) (hC : ∃ C, ∀ x, |g x| ≤ C) :
    IsAdapted B P T fun t ω => g (B t ω) :=
  ⟨hC.imp fun _ hC _ _ _ => hC _, fun ω => (hg.comp (hc ω)).continuousOn,
    fun _ _ => hg.measurable.comp (measurable_known le_rfl)⟩

/-- **Certificate for `prob.processes.ito-formula.proof`.** Let `B` be a Brownian motion with
continuous paths, `f` twice continuously differentiable with bounded `f'` and `f''`, and `T > 0`.
Then the process `f'(B_t)` belongs to `𝓗`, and almost surely
`f(B_T) = f(0) + ∫₀ᵀ f'(B_t) dB_t + ½ ∫₀ᵀ f''(B_t) dt`, where the stochastic integral is the map of
`prob.processes.ito`. -/
theorem ito_formula (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) (h1 : ∃ C, ∀ x, |deriv f x| ≤ C) (h2 : ∃ C, ∀ x, |deriv (deriv f) x| ≤ C) :
    ∃ F : closed B P T, (F.1 =ᵐ[space T P] fun z => deriv f (B z.1.toNNReal z.2)) ∧
      ∀ᵐ ω ∂P, f (B T ω) = f 0 + integral h T F ω +
        1 / 2 * ∫ t in (0 : ℝ)..T, deriv (deriv f) (B t.toNNReal ω) := by
  have := h.isProbabilityMeasure
  have c1 : Continuous (deriv f) := hf.continuous_deriv one_le_two
  have c2 : Continuous (deriv (deriv f)) := by
    have := hf.continuous_iteratedDeriv 2 le_rfl
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
  have a1 := adapted_comp (P := P) hc T c1 h1
  have a2 := adapted_comp (P := P) hc T c2 h2
  have ms (n i) : Measurable (step B T n i) := (h.measurable _).sub (h.measurable _)
  refine ⟨⟨_, process_mem h hT a1⟩, (memLp_process h hT a1).coeFn_toLp, ?_⟩
  -- Step 2
  have s2 : TendstoInMeasure P (fun n ω => ∑ i ∈ Finset.range (n + 1),
      deriv f (B (node T n i) ω) * step B T n i ω) atTop
        (integral h T ⟨_, process_mem h hT a1⟩) := by
    refine (tendstoInMeasure_of_tendsto_Lp (approx_int_tendsto h hT a1)).congr_left fun n => ?_
    exact ((approx hT a1 n).memLp_int h).coeFn_toLp.trans
      (ae_of_all _ fun ω => approx_int hT a1 n ω)
  -- Step 3
  have s3 : TendstoInMeasure P (fun n ω => 1 / 2 * ∑ i ∈ Finset.range (n + 1),
      deriv (deriv f) (B (node T n i) ω) * (step B T n i ω ^ 2 - T / (n + 1))) atTop 0 := by
    obtain ⟨C, hC⟩ := h2
    refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero ?_
    have := ENNReal.Tendsto.const_mul (a := ‖(1 / 2 : ℝ)‖ₑ) (squares h c2 hC T)
      (Or.inr eNorm_ne_top)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [sub_zero, ← eLpNorm_const_smul]; rfl
  -- Step 4
  have mV (n : ℕ) : Integrable (fun ω => ∑ i ∈ Finset.range (n + 1), step B T n i ω ^ 2) P ∧
      ∫ ω, ∑ i ∈ Finset.range (n + 1), step B T n i ω ^ 2 ∂P = T := by
    have q (i) := Brownian.Quadratic.variance_square (ms n i) (step_law h T n i)
    refine ⟨integrable_finsetSum _ fun i _ => (q i).1.integrable one_le_two, ?_⟩
    rw [integral_finsetSum _ fun i _ => (q i).1.integrable one_le_two]
    simp_rw [(q _).2.1]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  have mod : TendstoInMeasure P (modulus (deriv (deriv f)) B T) atTop 0 :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => (measurable_modulus h c2 T n).aestronglyMeasurable)
      (ae_of_all _ fun ω => modulus_tendsto hc c2 T ω)
  have mod0 (n ω) : 0 ≤ modulus (deriv (deriv f)) B T n ω := (osc_nonneg c2 _ _).trans
    (Finset.le_sup' (f := fun i => osc (deriv (deriv f)) (B (node T n i) ω, step B T n i ω))
      (Finset.mem_range.2 n.succ_pos))
  have s4 : TendstoInMeasure P (fun n ω => f (B T ω) - f 0 -
      ∑ i ∈ Finset.range (n + 1), deriv f (B (node T n i) ω) * step B T n i ω -
      1 / 2 * ∑ i ∈ Finset.range (n + 1),
        deriv (deriv f) (B (node T n i) ω) * step B T n i ω ^ 2) atTop 0 := by
    have := product_tendsto mod mod0 (fun n ω => Finset.sum_nonneg fun i _ => sq_nonneg _)
      (fun n => (mV n).1) (fun n => (mV n).2)
    rw [tendstoInMeasure_iff_norm] at this ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (this ε hε)
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hω ⊢
    have r := remainder h hf T n ω
    have p : 0 ≤ modulus (deriv (deriv f)) B T n ω * ∑ i ∈ Finset.range (n + 1),
        step B T n i ω ^ 2 := mul_nonneg (mod0 n ω) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    rw [abs_of_nonneg p]
    linarith
  -- Step 5
  have s5 : TendstoInMeasure P (fun (n : ℕ) ω => 1 / 2 * ∑ i ∈ Finset.range (n + 1),
      deriv (deriv f) (B (node T n i) ω) * (T / (n + 1))) atTop
        (fun ω => 1 / 2 * ∫ t in Ioc (0 : ℝ) T, deriv (deriv f) (B t.toNNReal ω)) := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_)
      (ae_of_all _ fun ω => (riemann hT a2 ω).const_mul _)
    exact ((Finset.measurable_fun_sum _ fun i _ =>
      (c2.measurable.comp (h.measurable _)).mul_const _).const_mul _).aestronglyMeasurable
  have total := add_tendsto (add_tendsto (add_tendsto s2 s5) s3) s4
  have const : TendstoInMeasure P (fun (_ : ℕ) ω => f (B T ω) - f 0) atTop
      fun ω => f (B T ω) - f 0 :=
    tendstoInMeasure_of_tendsto_ae (fun _ => ((hf.continuous.measurable.comp
      (h.measurable T)).sub_const _).aestronglyMeasurable) (ae_of_all _ fun _ => tendsto_const_nhds)
  have same := tendstoInMeasure_ae_unique const (total.congr_left fun n => ae_of_all _ fun ω => by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring)
  filter_upwards [same] with ω hω
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T)]
  simp only [Pi.zero_apply, add_zero] at hω
  linarith

end Arche.Lessons.Processes.ItoFormula

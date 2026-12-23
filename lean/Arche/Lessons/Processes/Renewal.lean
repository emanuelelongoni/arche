import Arche.Lessons.Processes.Shared

/-!
Renewals: `N_t/t → 1/μ` almost surely and in the mean, where the mean `μ ∈ (0, ∞]` of the waiting
times is an integral with values in `[0, ∞]`. The theorem for integer times and the statement of
all three parts together are in `RenewalIntegers.lean`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace Arche.Lessons.Processes.Renewal
open Shared
noncomputable section

/-! ### Step 1: almost sure convergence -/

variable {x : ℕ → ℝ}

/-- `S_N ≤ t < S_{N+1}` with `N = N_t` and `Sₙ/n → m` give `t/N_t → m`. -/
lemma limit_finite (h : Good x) {m : ℝ} (hm : 0 < m)
    (l : Tendsto (fun n : ℕ => arrival x n / n) atTop (𝓝 m)) :
    Tendsto (fun t : ℝ => count x t / t) atTop (𝓝 m⁻¹) := by
  have c := tendsto_count h
  have q : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
    have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
  have up := ((l.comp (tendsto_add_atTop_nat 1)).mul q).comp c
  rw [mul_one] at up
  have s : Tendsto (fun t : ℝ => t / count x t) atTop (𝓝 m) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (l.comp c) up ?_ ?_
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact div_le_div_of_nonneg_right (arrival_count_le h ht) (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop 0, c.eventually_ge_atTop 1] with t ht hc
      have e : (0 : ℝ) < count x t := by exact_mod_cast hc
      simp only [Function.comp]
      push_cast
      rw [div_mul_div_cancel₀ (by positivity)]
      exact div_le_div_of_nonneg_right (lt_arrival_count h ht).le e.le
  simpa [inv_div] using s.inv₀ hm.ne'

/-- The same for `Sₙ/n → ∞`. -/
lemma limit_infinite (h : Good x) (l : Tendsto (fun n : ℕ => arrival x n / n) atTop atTop) :
    Tendsto (fun t : ℝ => count x t / t) atTop (𝓝 0) := by
  have s : Tendsto (fun t : ℝ => t / count x t) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (l.comp (tendsto_count h))
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact div_le_div_of_nonneg_right (arrival_count_le h ht) (Nat.cast_nonneg _)
  simpa [inv_div, Function.comp_def] using tendsto_inv_atTop_zero.comp s

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ → Ω → ℝ}

/-- The mean `μ ∈ (0, ∞]` of the waiting times. -/
def mean (P : Measure Ω) (T : ℕ → Ω → ℝ) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (T 0 ω) ∂P

/-- The mean of `min (T₁, c)`. -/
def cutMean (P : Measure Ω) (T : ℕ → Ω → ℝ) (c : ℕ) : ℝ := ∫ ω, min (T 0 ω) (c + 1 : ℝ) ∂P

variable (h : Times P T)
include h

lemma mean_pos : 0 < mean P T := by
  have := h.indep.isProbabilityMeasure
  rw [mean, lintegral_pos_iff_support (h.meas 0).ennreal_ofReal]
  have : (Function.support fun ω => ENNReal.ofReal (T 0 ω)) =ᵐ[P] Set.univ := by
    filter_upwards [h.pos 0] with ω hω
    exact ⟨fun _ => trivial, fun _ => (ENNReal.ofReal_pos.mpr hω).ne'⟩
  simp [measure_congr this]

lemma cutMean_eq (c : ℕ) :
    ENNReal.ofReal (cutMean P T c) = ∫⁻ ω, ENNReal.ofReal (min (T 0 ω) (c + 1 : ℝ)) ∂P :=
  ofReal_integral_eq_lintegral_ofReal (h.integrable_cut (by positivity))
    (((h.cut (c := (c : ℝ) + 1) (by positivity)).pos 0).mono fun _ hω => hω.le)

/-- `μ_c → μ` for `c → ∞`. -/
lemma cutMean_tendsto :
    Tendsto (fun c => ENNReal.ofReal (cutMean P T c)) atTop (𝓝 (mean P T)) := by
  simp only [cutMean_eq h]
  refine lintegral_tendsto_of_tendsto_of_monotone (fun c =>
    ((h.cut (c := (c : ℝ) + 1) (by positivity)).meas 0).ennreal_ofReal.aemeasurable)
    (.of_forall fun ω a b hab => ENNReal.ofReal_le_ofReal (min_le_min_left _ ?_))
    (.of_forall fun ω => ?_)
  · have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  · obtain ⟨n, hn⟩ := exists_nat_ge (T 0 ω)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop n] with c hc
    rw [min_eq_left]
    have : (n : ℝ) ≤ c := by exact_mod_cast hc
    linarith

/-- **Part (a)** (step 1). -/
theorem almost_surely : ∀ᵐ ω ∂P, (∀ t : ℝ, {n | 1 ≤ n ∧ arrival (fun i => T i ω) n ≤ t}.Finite) ∧
    Tendsto (fun t : ℝ => count (fun i => T i ω) t / t) atTop (𝓝 (mean P T)⁻¹.toReal) := by
  have fin : ∀ᵐ ω ∂P, ∀ t : ℝ, {n | 1 ≤ n ∧ arrival (fun i => T i ω) n ≤ t}.Finite := by
    filter_upwards [h.good] with ω g t
    obtain ⟨m, hm⟩ := (g.2.eventually_gt_atTop t).exists_forall_of_atTop
    refine (Set.finite_lt_nat m).subset fun n hn => ?_
    by_contra hc
    exact absurd hn.2 (not_le.mpr (hm n (not_lt.mp hc)))
  refine fin.and ?_
  rcases eq_or_ne (mean P T) ∞ with e | e
  · -- infinite mean: apply the law of large numbers to `min (Tᵢ, c)`
    have a := ae_all_iff.mpr fun c : ℕ =>
      (h.cut (c := (c : ℝ) + 1) (by positivity)).strong_law (h.integrable_cut (by positivity))
    filter_upwards [h.good, a] with ω g l
    rw [e, ENNReal.inv_top, ENNReal.toReal_zero]
    refine limit_infinite g (tendsto_atTop.mpr fun K => ?_)
    have m := cutMean_tendsto h
    rw [e] at m
    obtain ⟨c, hc⟩ := (m.eventually (lt_mem_nhds (ENNReal.ofReal_lt_top (r := K)))).exists
    have hc' : K < cutMean P T c := (ENNReal.ofReal_lt_ofReal_iff'.mp hc).1
    filter_upwards [(l c).eventually (lt_mem_nhds hc')] with n hn
    exact hn.le.trans (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => min_le_left _ _) (Nat.cast_nonneg _))
  · have nn : 0 ≤ᵐ[P] T 0 := (h.pos 0).mono fun _ hω => hω.le
    have int : Integrable (T 0) P := (lintegral_ofReal_ne_top_iff_integrable
      (h.meas 0).aestronglyMeasurable nn).mp e
    have m : (mean P T).toReal = ∫ ω, T 0 ω ∂P :=
      (integral_eq_lintegral_of_nonneg_ae nn (h.meas 0).aestronglyMeasurable).symm
    filter_upwards [h.good, h.strong_law int] with ω g l
    rw [ENNReal.toReal_inv, m]
    exact limit_finite g (m ▸ ENNReal.toReal_pos (mean_pos h).ne' e) l

/-! ### Step 2: convergence of the means -/

lemma measurable_counts (t : ℝ) : Measurable fun ω => count (fun i => T i ω) t :=
  (measurable_count t).comp (measurable_pi_iff.mpr h.meas)

/-- Wald's identity: for times that are at most `c` the sum of the first `N_t + 1` times has the
mean `μ E(N_t + 1)`; and it is at most `t + c`. -/
lemma wald {c : ℝ} (hc : ∀ i ω, T i ω ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (arrival (fun i => T i ω) (count (fun i => T i ω) t + 1)) ∂P =
      mean P T * ∫⁻ ω, (count (fun i => T i ω) t + 1 : ℕ) ∂P ∧
    mean P T * ∫⁻ ω, (count (fun i => T i ω) t + 1 : ℕ) ∂P ≤ ENNReal.ofReal (t + c) := by
  have := h.indep.isProbabilityMeasure
  have mS (k : ℕ) : Measurable fun ω => arrival (fun i => T i ω) k :=
    (measurable_arrival k).comp (measurable_pi_iff.mpr h.meas)
  -- the event `N_t + 1 ≥ k + 1`
  let E : ℕ → Set Ω := fun k => {ω | arrival (fun i => T i ω) k ≤ t}
  have mE (k : ℕ) : MeasurableSet (E k) := mS k measurableSet_Iic
  have sum_ind (ω : Ω) (g : Good fun i => T i ω) (a : ℕ → ℝ≥0∞) :
      ∑ k ∈ Finset.range (count (fun i => T i ω) t + 1), a k =
        ∑' k, a k * (E k).indicator 1 ω := by
    rw [tsum_eq_sum (s := Finset.range (count (fun i => T i ω) t + 1))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have : ω ∈ E k := (le_count g ht k).mp (by simpa [Nat.lt_succ_iff] using hk)
      simp [this]
    · intro k hk
      have : ω ∉ E k := fun e => hk (by simpa [Nat.lt_succ_iff] using (le_count g ht k).mpr e)
      simp [this]
  have eq : ∫⁻ ω, ENNReal.ofReal (arrival (fun i => T i ω) (count (fun i => T i ω) t + 1)) ∂P =
      mean P T * ∫⁻ ω, (count (fun i => T i ω) t + 1 : ℕ) ∂P := by
    calc
      _ = ∫⁻ ω, ∑' k, ENNReal.ofReal (T k ω) * (E k).indicator 1 ω ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [h.good] with ω g
        rw [← sum_ind ω g, arrival, ENNReal.ofReal_sum_of_nonneg fun i _ => (g.1 i).le]
      _ = ∑' k, ∫⁻ ω, ENNReal.ofReal (T k ω) * (E k).indicator 1 ω ∂P :=
        lintegral_tsum fun k => ((h.meas k).ennreal_ofReal.mul
          (measurable_one.indicator (mE k))).aemeasurable
      _ = ∑' k, mean P T * P (E k) := by
        refine tsum_congr fun k => ?_
        -- the event is determined by the first `k` times, so it is independent of `T_{k+1}`
        have ind : IndepFun (fun ω => ENNReal.ofReal (T k ω))
              ((E k).indicator (1 : Ω → ℝ≥0∞)) P := by
          have i := (h.indep.indepFun_sum_range_succ h.meas k).symm.comp
            ENNReal.measurable_ofReal (measurable_one.indicator (measurableSet_Iic (a := t)) :
              Measurable ((Set.Iic t).indicator (1 : ℝ → ℝ≥0∞)))
          have e : (E k).indicator (1 : Ω → ℝ≥0∞) =
              (Set.Iic t).indicator 1 ∘ ∑ j ∈ Finset.range k, T j := by
            funext ω
            simp [Set.indicator, E, arrival, Finset.sum_apply]
          rw [e]; exact i
        have := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (h.meas k).ennreal_ofReal
          (measurable_one.indicator (mE k)) ind
        simp only [Pi.mul_apply] at this
        rw [this, lintegral_indicator_one (mE k), mean]
        congr 1
        exact ((h.ident k).comp ENNReal.measurable_ofReal).lintegral_eq
      _ = mean P T * ∑' k, P (E k) := ENNReal.tsum_mul_left
      _ = _ := by
        congr 1
        simp only [← lintegral_indicator_one (mE _)]
        rw [← lintegral_tsum fun k => (measurable_one.indicator (mE k)).aemeasurable]
        refine lintegral_congr_ae ?_
        filter_upwards [h.good] with ω g
        have := sum_ind ω g fun _ => 1
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul] at this
        exact this.symm
  refine ⟨eq, eq ▸ ?_⟩
  calc
    _ ≤ ∫⁻ _, ENNReal.ofReal (t + c) ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [h.good] with ω g
      rw [arrival_succ]
      exact ENNReal.ofReal_le_ofReal (add_le_add (arrival_count_le g ht) (hc _ _))
    _ = _ := by simp

/-- The upper bound for `E(N_t)` from the cut-off at `c + 1`. -/
lemma upper (c : ℕ) {t : ℝ} (ht : 0 ≤ t) : ∫⁻ ω, count (fun i => T i ω) t ∂P ≤
    (ENNReal.ofReal (cutMean P T c))⁻¹ * ENNReal.ofReal (t + (c + 1)) := by
  have hc : (0 : ℝ) < c + 1 := by positivity
  have w := (wald (h.cut hc) (fun i ω => min_le_right _ _) ht).2
  have e : mean P (fun i ω => min (T i ω) (c + 1 : ℝ)) = ENNReal.ofReal (cutMean P T c) :=
    (cutMean_eq h c).symm
  rw [e] at w
  have p : ENNReal.ofReal (cutMean P T c) ≠ 0 := (ENNReal.ofReal_pos.mpr (h.mean_cut_pos hc)).ne'
  refine le_trans (lintegral_mono_ae ?_) ((ENNReal.mul_le_iff_le_inv p ENNReal.ofReal_ne_top).mp w)
  filter_upwards [h.good, (h.cut hc).good] with ω g g'
  have : count (fun i => T i ω) t ≤ count (fun i => min (T i ω) (c + 1 : ℝ)) t :=
    (le_count g' ht _).mpr ((Finset.sum_le_sum fun i _ => min_le_left _ _).trans
      (arrival_count_le g ht))
  exact_mod_cast this.trans (Nat.le_succ _)

/-- **Part (b)** (step 2), with Fatou's lemma for the lower and the cut-off for the upper bound. -/
theorem in_mean : (∀ t : ℝ, 0 ≤ t → Integrable (fun ω => (count (fun i => T i ω) t : ℝ)) P) ∧
    Tendsto (fun t : ℝ => (∫ ω, (count (fun i => T i ω) t : ℝ) ∂P) / t) atTop
      (𝓝 (mean P T)⁻¹.toReal) := by
  have mc (t : ℝ) : Measurable fun ω => (count (fun i => T i ω) t : ℝ≥0∞) :=
    (measurable_of_countable _).comp (measurable_counts h t)
  have mr (t : ℝ) : Measurable fun ω => (count (fun i => T i ω) t : ℝ) :=
    (measurable_of_countable _).comp (measurable_counts h t)
  have p (c : ℕ) : ENNReal.ofReal (cutMean P T c) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (h.mean_cut_pos (by positivity))).ne'
  have fin {t : ℝ} (ht : 0 ≤ t) : ∫⁻ ω, count (fun i => T i ω) t ∂P ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (p 0)) ENNReal.ofReal_ne_top)
      (upper h 0 ht)
  have re (t : ℝ) : ∫ ω, (count (fun i => T i ω) t : ℝ) ∂P =
      (∫⁻ ω, count (fun i => T i ω) t ∂P).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => Nat.cast_nonneg _)
      (mr t).aestronglyMeasurable]
    simp only [ENNReal.ofReal_natCast]
  refine ⟨fun t ht => ⟨(mr t).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => Nat.cast_nonneg _)]
    simpa only [ENNReal.ofReal_natCast] using (fin ht).lt_top
  -- the limit in `[0, ∞]`
  have lim : Tendsto (fun t : ℝ => ∫⁻ ω, count (fun i => T i ω) t / ENNReal.ofReal t ∂P) atTop
      (𝓝 (mean P T)⁻¹) := by
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
    · calc
        (mean P T)⁻¹ = ∫⁻ _, (mean P T)⁻¹ ∂P := by
          have := h.indep.isProbabilityMeasure
          simp
        _ = ∫⁻ ω, liminf (fun t : ℝ => (count (fun i => T i ω) t : ℝ≥0∞) / ENNReal.ofReal t)
            atTop ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [almost_surely h] with ω hω
          have l := ENNReal.tendsto_ofReal hω.2
          rw [ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr (mean_pos h).ne')] at l
          refine (l.congr' ?_).liminf_eq.symm
          filter_upwards [eventually_gt_atTop 0] with t ht
          rw [ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_natCast]
        _ ≤ _ := lintegral_liminf_le fun t => (mc t).div_const _
    · refine ge_of_tendsto' ((continuous_inv.tendsto _).comp (cutMean_tendsto h)) fun c => ?_
      have b : Tendsto (fun t : ℝ => (ENNReal.ofReal (cutMean P T c))⁻¹ *
          ENNReal.ofReal ((t + (c + 1)) / t)) atTop (𝓝 (ENNReal.ofReal (cutMean P T c))⁻¹) := by
        have : Tendsto (fun t : ℝ => (t + (c + 1)) / t) atTop (𝓝 1) := by
          have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (c + 1 : ℝ) |>.const_add 1
          rw [mul_zero, add_zero] at this
          refine this.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with t ht
          field_simp
        have := ENNReal.Tendsto.const_mul (a := (ENNReal.ofReal (cutMean P T c))⁻¹)
          (ENNReal.tendsto_ofReal this) (.inr (ENNReal.inv_ne_top.mpr (p c)))
        simpa using this
      refine le_trans (limsup_le_limsup ?_) b.limsup_eq.le
      filter_upwards [eventually_gt_atTop 0] with t ht
      simp only [ENNReal.div_eq_inv_mul]
      rw [lintegral_const_mul _ (mc t), div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_inv_of_pos ht, mul_left_comm]
      gcongr
      exact upper h c ht.le
  refine ((ENNReal.tendsto_toReal (ENNReal.inv_ne_top.mpr (mean_pos h).ne')).comp lim).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp, ENNReal.div_eq_inv_mul]
  rw [lintegral_const_mul _ (mc t), re, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal ht.le]
  ring
end
end Arche.Lessons.Processes.Renewal

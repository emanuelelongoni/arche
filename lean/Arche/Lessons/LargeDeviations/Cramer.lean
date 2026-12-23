import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance
import Arche.Lessons.LargeDeviations.Principle
import Arche.Lessons.LargeDeviations.RateFunction

/-!
# Cramér's theorem on the line

The inequality `(*)` of the atom is proved for a law `ν` on the line and the mean of the coordinates
under the product measure on `Fin n → ℝ`. The theorem is then stated for random variables.
-/

open Filter MeasureTheory Set Topology ExpGrowth ProbabilityTheory
open scoped ENNReal
open Arche.Lessons.LargeDeviations.Legendre Arche.Lessons.LargeDeviations.Principle
  Arche.Lessons.LargeDeviations.RateFunction

namespace Arche.Lessons.LargeDeviations.Cramer

/-- The event that the mean of the coordinates lies in `(-δ, δ)`. -/
def Near (δ : ℝ) (n : ℕ) : Set (Fin n → ℝ) := {z | |(∑ i, z i) / n| < δ}

lemma measurableSet_near (δ : ℝ) (n : ℕ) : MeasurableSet (Near δ n) :=
  measurableSet_lt (by fun_prop) measurable_const

/-- `P(|N_n| < δ)` for the mean `N_n` of `n` independent variables with the law `ν`. -/
noncomputable def near (ν : Measure ℝ) (δ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin n ↦ ν) (Near δ n)

section Star

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-! ### Step 4: bounded variables with values on both sides -/

omit [IsProbabilityMeasure ν] in
/-- If `ν` charges both sides of `0`, it charges both `[r, ∞)` and `(-∞, -r]` for some `r > 0`. -/
lemma exists_r (hpos : 0 < ν (Ioi 0)) (hneg : 0 < ν (Iio 0)) :
    ∃ r > 0, 0 < ν {y | r ≤ y} ∧ 0 < ν {y | y ≤ -r} := by
  have h1 : ∃ k : ℕ, 0 < ν {y | (1 / ((k : ℝ) + 1)) ≤ y} := by
    by_contra! h
    refine hpos.ne' (measure_mono_null (fun y (hy : 0 < y) ↦ ?_)
      (measure_iUnion_null fun k ↦ le_antisymm (h k) zero_le))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hy
    exact mem_iUnion.2 ⟨k, hk.le⟩
  have h2 : ∃ k : ℕ, 0 < ν {y | y ≤ -(1 / ((k : ℝ) + 1))} := by
    by_contra! h
    refine hneg.ne' (measure_mono_null (fun y (hy : y < 0) ↦ ?_)
      (measure_iUnion_null fun k ↦ le_antisymm (h k) zero_le))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.2 hy)
    refine mem_iUnion.2 ⟨k, ?_⟩
    change y ≤ -(1 / ((k : ℝ) + 1))
    linarith
  obtain ⟨k, hk⟩ := h1
  obtain ⟨j, hj⟩ := h2
  refine ⟨min (1 / ((k : ℝ) + 1)) (1 / ((j : ℝ) + 1)), by positivity,
    hk.trans_le (measure_mono fun y (hy : _ ≤ y) ↦ (min_le_left _ _).trans hy),
    hj.trans_le (measure_mono fun y (hy : y ≤ _) ↦ ?_)⟩
  exact hy.trans (neg_le_neg (min_le_right _ _))

/-- `Λ` grows at least like `|t| r`, so its sublevel sets are compact. -/
lemma sublevel_compact (hpos : 0 < ν (Ioi 0)) (hneg : 0 < ν (Iio 0)) (c : ℝ) :
    IsCompact {t | logMoment id ν t ≤ c} := by
  obtain ⟨r, hr, h1, h2⟩ := exists_r hpos hneg
  have hlog : ∀ A : Set ℝ, 0 < ν A → ∃ q : ℝ, ENNReal.log (ν A) = q := fun A hA ↦
    ⟨_, ENNReal.log_pos_real hA.ne' (measure_ne_top ν A)⟩
  obtain ⟨q1, hq1⟩ := hlog _ h1
  obtain ⟨q2, hq2⟩ := hlog _ h2
  refine (isCompact_closedBall (0 : ℝ) ((c - min q1 q2) / r)).of_isClosed_subset
    (logMoment_lsc aemeasurable_id c) fun t ht' ↦ ?_
  have ht : logMoment id ν t ≤ c := ht'
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, le_div_iff₀ hr]
  rcases le_total 0 t with h | h
  · have h3 := chernoff_right (P := ν) aemeasurable_id r h
    simp only [id] at h3
    rw [hq1, ← EReal.coe_neg, sub_le_coe_iff] at h3
    have := h3.trans ht
    rw [EReal.coe_le_coe_iff] at this
    rw [abs_of_nonneg h]
    linarith [min_le_left q1 q2]
  · have h3 := chernoff_left (P := ν) aemeasurable_id (-r) h
    simp only [id] at h3
    rw [hq2, ← EReal.coe_neg, sub_le_coe_iff] at h3
    have := h3.trans ht
    rw [EReal.coe_le_coe_iff] at this
    rw [abs_of_nonpos h]
    linarith [min_le_right q1 q2]

/-- So `Λ` has a smallest value. -/
lemma exists_min (hpos : 0 < ν (Ioi 0)) (hneg : 0 < ν (Iio 0)) :
    ∃ η, ∀ t, logMoment id ν η ≤ logMoment id ν t := by
  have h0 := logMoment_zero (X := (id : ℝ → ℝ)) (P := ν)
  have hne : ({t | logMoment id ν t ≤ (0 : ℝ)} : Set ℝ).Nonempty := ⟨0, by simp [h0]⟩
  have hlsc : LowerSemicontinuous (logMoment id ν) :=
    (logMoment_lsc aemeasurable_id).lowerSemicontinuous (logMoment_ne_bot aemeasurable_id)
  obtain ⟨η, hη, hmin⟩ := (hlsc.lowerSemicontinuousOn _).exists_isMinOn hne
    (sublevel_compact hpos hneg 0)
  refine ⟨η, fun t ↦ ?_⟩
  rcases le_or_gt (logMoment id ν t) ((0 : ℝ) : EReal) with h | h
  · exact hmin h
  · exact le_trans hη h.le

/-- The product of measures with densities has the product of the densities. -/
lemma pi_withDensity {g : ℝ → ℝ≥0∞} (hg : Measurable g) [IsProbabilityMeasure (ν.withDensity g)]
    (n : ℕ) : (Measure.pi fun _ : Fin n ↦ ν.withDensity g)
      = (Measure.pi fun _ : Fin n ↦ ν).withDensity fun z ↦ ∏ i, g (z i) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hbox : ∀ z : Fin n → ℝ, (univ.pi s).indicator (fun z ↦ ∏ i, g (z i)) z
      = ∏ i, (s i).indicator g (z i) := by
    intro z
    by_cases hz : z ∈ univ.pi s
    · rw [indicator_of_mem hz]
      exact Finset.prod_congr rfl fun i _ ↦ (indicator_of_mem (hz i (mem_univ i)) g).symm
    · rw [indicator_of_notMem hz]
      obtain ⟨i, hi⟩ := not_forall.1 fun h ↦ hz (mem_univ_pi.2 h)
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi g)).symm
  have hind : iIndepFun (fun (i : Fin n) (z : Fin n → ℝ) ↦ (s i).indicator g (z i))
      (Measure.pi fun _ : Fin n ↦ ν) :=
    iIndepFun_pi (X := fun i ↦ (s i).indicator g) fun i ↦ (hg.indicator (hs i)).aemeasurable
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs), lintegral_congr hbox,
    lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
      fun i ↦ (hg.indicator (hs i)).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  exact (measurePreserving_eval (fun _ : Fin n ↦ ν) i).lintegral_comp (hg.indicator (hs i))

/-- The law of large numbers in the form that is needed: for a law with the mean `0` and a finite
second moment the mean of the coordinates is near `0` with a probability of at least `1 / 2`. -/
lemma half_le_near (h2 : MemLp id 2 ν) (hmean : ∫ y, y ∂ν = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (1 / 2 : ℝ≥0∞) ≤ near ν ε n := by
  have hlim : Tendsto (fun n : ℕ ↦ Var[id; ν] / ε ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  set π := Measure.pi fun _ : Fin n ↦ ν with hπ
  set S : (Fin n → ℝ) → ℝ := ∑ i, fun z ↦ id (z i) with hS
  have hSz : ∀ z, S z = ∑ i, z i := fun z ↦ by simp [hS]
  have hmem : ∀ i : Fin n, MemLp (fun z : Fin n → ℝ ↦ id (z i)) 2 π := fun i ↦
    h2.comp_measurePreserving (measurePreserving_eval _ i)
  have hSmem : MemLp S 2 π := memLp_finsetSum' _ fun i _ ↦ hmem i
  have hvar : Var[S; π] = n * Var[id; ν] := by
    rw [hS, hπ, variance_sum_pi (X := fun _ ↦ id) fun _ ↦ h2]; simp
  have hES : ∫ z, S z ∂π = 0 := by
    simp_rw [hSz]
    rw [integral_finsetSum (f := fun (i : Fin n) (z : Fin n → ℝ) ↦ z i) _
      fun i _ ↦ (hmem i).integrable (by norm_num)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h3 := integral_map (μ := π) (φ := fun z : Fin n → ℝ ↦ z i) (f := fun y : ℝ ↦ y)
      (measurable_pi_apply i).aemeasurable (by fun_prop)
    rw [← h3, hπ, (measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq, hmean]
  have hcheb := meas_ge_le_variance_div_sq hSmem (mul_pos hε hn0')
  rw [hES] at hcheb
  have hcompl : (Near ε n)ᶜ ⊆ {z | ε * n ≤ |S z - 0|} := by
    intro z hz
    have hz' : ε ≤ |(∑ i, z i) / n| := not_lt.1 hz
    rw [abs_div, abs_of_pos hn0', le_div_iff₀ hn0'] at hz'
    simpa [hSz] using hz'
  have hle : π (Near ε n)ᶜ ≤ 1 / 2 := by
    refine (measure_mono hcompl).trans (hcheb.trans ?_)
    rw [hvar]
    have e : (n : ℝ) * Var[id; ν] / (ε * n) ^ 2 = Var[id; ν] / ε ^ 2 / n := by field_simp
    rw [e]
    refine (ENNReal.ofReal_le_ofReal hn).trans ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hone := prob_add_prob_compl (μ := π) (measurableSet_near ε n)
  change _ ≤ π (Near ε n)
  by_contra! hlt
  have : π (Near ε n) + π (Near ε n)ᶜ < 1 := by
    calc _ < 1 / 2 + 1 / 2 := ENNReal.add_lt_add_of_lt_of_le (measure_ne_top _ _) hlt hle
      _ = 1 := ENNReal.add_halves 1
  exact this.ne hone

/-- The change of the law. On the event the product of the densities is at most
`exp (n (|η| ε - ℓ(η)))`. -/
lemma near_tilted_le {η : ℝ} (hint : Integrable (fun y ↦ Real.exp (η * y)) ν) (ε : ℝ) {n : ℕ}
    (hn : 0 < n) :
    near (ν.tilted (η * ·)) ε n ≤
      ENNReal.ofReal (Real.exp (n * (|η| * ε - Real.log (∫ y, Real.exp (η * y) ∂ν))))
        * near ν ε n := by
  set Z := ∫ y, Real.exp (η * y) ∂ν with hZ
  have hZ0 : 0 < Z := integral_exp_pos hint
  have hprob := isProbabilityMeasure_tilted hint
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hprob' : IsProbabilityMeasure
    (ν.withDensity fun y ↦ ENNReal.ofReal (Real.exp (η * y) / Z)) := hprob
  have e : near (ν.tilted (η * ·)) ε n = ((Measure.pi fun _ : Fin n ↦ ν).withDensity
      fun z ↦ ∏ i, ENNReal.ofReal (Real.exp (η * z i) / Z)) (Near ε n) := by
    rw [← pi_withDensity (ν := ν) (g := fun y ↦ ENNReal.ofReal (Real.exp (η * y) / Z))
      (by fun_prop)]
    rfl
  rw [e, withDensity_apply _ (measurableSet_near ε n), near, ← setLIntegral_const]
  refine setLIntegral_mono (by fun_prop) fun z hz ↦ ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by positivity]
  apply ENNReal.ofReal_le_ofReal
  have hz' : |(∑ i, z i) / n| < ε := hz
  have h1 : ∏ i, Real.exp (η * z i) / Z = Real.exp (η * ∑ i, z i - n * Real.log Z) := by
    rw [Finset.prod_div_distrib, ← Real.exp_sum, ← Finset.mul_sum, Real.exp_sub,
      Real.exp_natCast_mul, Real.exp_log hZ0]
    simp
  rw [h1]
  apply Real.exp_le_exp.2
  have h2 : η * ∑ i, z i = n * (η * ((∑ i, z i) / n)) := by field_simp
  have h3 : η * ((∑ i, z i) / n) ≤ |η| * ε := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hz'.le (abs_nonneg _)
  rw [h2, mul_sub]
  linarith [mul_le_mul_of_nonneg_left h3 hn0.le]

/-- Step 4. The inequality `(*)` for a bounded variable with values on both sides of `0`. -/
lemma star_bounded {K : ℝ} (hK : ∀ᵐ y ∂ν, y ∈ Icc (-K) K) (hpos : 0 < ν (Ioi 0))
    (hneg : 0 < ν (Iio 0)) {δ : ℝ} (hδ : 0 < δ) :
    ⨅ t, logMoment id ν t ≤ expGrowthInf (near ν δ) := by
  have hint : ∀ t, Integrable (fun y ↦ Real.exp (t * y)) ν := fun t ↦
    integrable_exp_mul_of_mem_Icc (X := id) aemeasurable_id hK
  have hfin : ∀ t, logMoment id ν t ≠ ⊤ := fun t ↦
    (logMoment_ne_top_iff aemeasurable_id t).2 (hint t)
  obtain ⟨η, hη⟩ := exists_min hpos hneg
  set Z := ∫ y, Real.exp (η * y) ∂ν with hZ
  have hval : logMoment id ν η = Real.log Z := logMoment_eq_log (X := id) (hint η)
  refine (iInf_le _ η).trans ?_
  -- the derivative vanishes at `η`
  have hZ0 : 0 < Z := integral_exp_pos (hint η)
  have hder := logMoment_hasDerivAt (X := id) (P := ν) aemeasurable_id (t := η) (by
    have : {t | logMoment id ν t < ⊤} = univ :=
      eq_univ_of_forall fun t ↦ lt_top_iff_ne_top.2 (hfin t)
    rw [this]; simp)
  have hmin : IsLocalMin (fun t ↦ (logMoment id ν t).toReal) η :=
    Eventually.of_forall fun t ↦ EReal.toReal_le_toReal (hη t)
      (logMoment_ne_bot aemeasurable_id η) (hfin t)
  have h0 : ∫ y, y * Real.exp (η * y) ∂ν = 0 := by
    have := hmin.hasDerivAt_eq_zero hder
    simpa [hZ0.ne', ← hZ] using this
  -- the changed law
  have hprob := isProbabilityMeasure_tilted (hint η)
  have hmean : ∫ y, y ∂(ν.tilted (η * ·)) = 0 := by
    rw [integral_tilted]
    have : ∀ y : ℝ, (Real.exp (η * y) / Z) • y = Z⁻¹ * (y * Real.exp (η * y)) := fun y ↦ by
      rw [smul_eq_mul]; ring
    simp_rw [← hZ, this, integral_const_mul, h0, mul_zero]
  have hmem : MemLp id 2 (ν.tilted (η * ·)) := by
    refine MemLp.of_bound (by fun_prop) K ?_
    filter_upwards [(tilted_absolutelyContinuous ν (η * ·)).ae_le hK] with y hy
    exact abs_le.2 hy
  refine EReal.ge_of_forall_gt_iff_ge.1 fun c hc ↦ ?_
  rw [hval, EReal.coe_lt_coe_iff] at hc
  -- choose `ε`
  obtain ⟨ε, hε, hεδ, hεc⟩ : ∃ ε > 0, ε ≤ δ ∧ c ≤ Real.log Z - |η| * ε := by
    refine ⟨min δ ((Real.log Z - c) / (|η| + 1)), lt_min hδ (div_pos (by linarith)
      (by positivity)), min_le_left _ _, ?_⟩
    have h1 : (|η| + 1) * min δ ((Real.log Z - c) / (|η| + 1)) ≤ Real.log Z - c := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq ?_
      field_simp
    have h2 : 0 ≤ min δ ((Real.log Z - c) / (|η| + 1)) :=
      le_min hδ.le (div_nonneg (by linarith) (by positivity))
    nlinarith
  have hbound : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ≥0∞) * EReal.exp ((c : EReal) * n) ≤ near ν δ n := by
    filter_upwards [half_le_near hmem hmean hε, eventually_gt_atTop 0] with n hn hn0
    have h1 := hn.trans (near_tilted_le (hint η) ε hn0)
    have e : EReal.exp ((c : EReal) * n) = ENNReal.ofReal (Real.exp (c * n)) := by
      rw [← EReal.exp_coe]; congr 1
    calc (1 / 2 : ℝ≥0∞) * EReal.exp ((c : EReal) * n)
        ≤ (ENNReal.ofReal (Real.exp (n * (|η| * ε - Real.log Z))) * near ν ε n)
          * ENNReal.ofReal (Real.exp (c * n)) := by rw [e]; gcongr
      _ = ENNReal.ofReal (Real.exp (n * (|η| * ε - Real.log Z) + c * n)) * near ν ε n := by
          rw [Real.exp_add, ENNReal.ofReal_mul (by positivity)]; ring
      _ ≤ 1 * near ν ε n := by
          gcongr
          rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
          have : (0 : ℝ) ≤ n := n.cast_nonneg
          nlinarith
      _ ≤ near ν δ n := by
          rw [one_mul]
          exact measure_mono fun z (hz : _ < ε) ↦ lt_of_lt_of_le hz hεδ
  calc (c : EReal) = expGrowthInf fun n ↦ EReal.exp ((c : EReal) * n) := expGrowthInf_exp.symm
    _ ≤ _ := expGrowthInf_of_eventually_ge (by simp) hbound

/-! ### Step 5: variables with values on both sides -/

/-- `ℓ_k(t) = ln E(exp (t Y); |Y| ≤ k)`. -/
noncomputable def cut (ν : Measure ℝ) (k : ℕ) (t : ℝ) : EReal :=
  ENNReal.log (∫⁻ y in Icc (-(k : ℝ)) k, ENNReal.ofReal (Real.exp (t * y)) ∂ν)

/-- `ℓ_k(t) = ln P(|Y| ≤ k) + ln E(exp (t Y^(k)))`, where `Y^(k)` has the conditional law. -/
lemma cut_eq {k : ℕ} (hk : ν (Icc (-(k : ℝ)) k) ≠ 0) (t : ℝ) :
    cut ν k t = ENNReal.log (ν (Icc (-(k : ℝ)) k))
      + logMoment id (ν[|Icc (-(k : ℝ)) k]) t := by
  rw [cut, logMoment, ← ENNReal.log_mul_add, ProbabilityTheory.cond, lintegral_smul_measure,
    smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel hk (measure_ne_top _ _), one_mul]
  rfl

/-- If all `n` variables lie in `[-k, k]`, they are independent with the conditional law. -/
lemma pow_mul_near_cond_le {B : Set ℝ} (hB : ν B ≠ 0) (δ : ℝ) (n : ℕ) :
    ν B ^ n * near (ν[|B]) δ n ≤ near ν δ n := by
  have hprob := cond_isProbabilityMeasure hB
  have h1 : ν.restrict B = ν B • ν[|B] := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hB (measure_ne_top _ _), one_smul]
  have h2 : (Measure.pi fun _ : Fin n ↦ ν).restrict (univ.pi fun _ ↦ B)
      = ν B ^ n • Measure.pi fun _ : Fin n ↦ ν[|B] := by
    rw [Measure.restrict_pi_pi]
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [h1, smul_apply, Measure.pi_pi]
    simp [Finset.prod_mul_distrib]
  calc ν B ^ n * near (ν[|B]) δ n
      = (ν B ^ n • Measure.pi fun _ : Fin n ↦ ν[|B]) (Near δ n) := by simp [near]
    _ ≤ near ν δ n := by rw [← h2]; exact Measure.restrict_apply_le _ _

lemma near_le_one (δ : ℝ) (n : ℕ) : near ν δ n ≤ 1 := prob_le_one

/-- Step 5. The inequality `(*)` if `Y` has values on both sides of `0`. -/
lemma star_two_sided (hpos : 0 < ν (Ioi 0)) (hneg : 0 < ν (Iio 0)) {δ : ℝ} (hδ : 0 < δ) :
    ⨅ t, logMoment id ν t ≤ expGrowthInf (near ν δ) := by
  -- the integer `K`
  obtain ⟨K1, hK1⟩ : ∃ K : ℕ, 0 < ν (Ioc 0 (K : ℝ)) := by
    by_contra! h
    refine hpos.ne' (measure_mono_null (fun y (hy : 0 < y) ↦ ?_)
      (measure_iUnion_null fun k ↦ le_antisymm (h k) zero_le))
    obtain ⟨k, hk⟩ := exists_nat_ge y
    exact mem_iUnion.2 ⟨k, hy, hk⟩
  obtain ⟨K2, hK2⟩ : ∃ K : ℕ, 0 < ν (Ico (-(K : ℝ)) 0) := by
    by_contra! h
    refine hneg.ne' (measure_mono_null (fun y (hy : y < 0) ↦ ?_)
      (measure_iUnion_null fun k ↦ le_antisymm (h k) zero_le))
    obtain ⟨k, hk⟩ := exists_nat_ge (-y)
    exact mem_iUnion.2 ⟨k, by linarith, hy⟩
  set B : ℕ → Set ℝ := fun j ↦ Icc (-((K1 + K2 + j : ℕ) : ℝ)) ((K1 + K2 + j : ℕ) : ℝ) with hB
  have hBm : ∀ j, MeasurableSet (B j) := fun j ↦ measurableSet_Icc
  have hKR : ∀ j, (K1 : ℝ) ≤ ((K1 + K2 + j : ℕ) : ℝ) ∧ (K2 : ℝ) ≤ ((K1 + K2 + j : ℕ) : ℝ) :=
    fun j ↦ ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩
  have hB1 : ∀ j, 0 < ν (B j ∩ Ioi 0) := fun j ↦ hK1.trans_le (measure_mono fun y hy ↦
    ⟨⟨by linarith [hy.1, (hKR j).1, (K1.cast_nonneg : (0 : ℝ) ≤ K1)], hy.2.trans (hKR j).1⟩, hy.1⟩)
  have hB2 : ∀ j, 0 < ν (B j ∩ Iio 0) := fun j ↦ hK2.trans_le (measure_mono fun y hy ↦
    ⟨⟨by linarith [hy.1, (hKR j).2],
      by linarith [show y < 0 from hy.2, (hKR j).2, (K2.cast_nonneg : (0 : ℝ) ≤ K2)]⟩, hy.2⟩)
  have hB0 : ∀ j, ν (B j) ≠ 0 := fun j ↦
    ((hB1 j).trans_le (measure_mono inter_subset_left)).ne'
  have hprob : ∀ j, IsProbabilityMeasure (ν[|B j]) := fun j ↦ cond_isProbabilityMeasure (hB0 j)
  have hinv : ∀ j, (ν (B j))⁻¹ ≠ 0 := fun j ↦ ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have hc1 : ∀ j, 0 < ν[|B j] (Ioi 0) := fun j ↦ by
    rw [cond_apply (hBm j)]; exact ENNReal.mul_pos (hinv j) (hB1 j).ne'
  have hc2 : ∀ j, 0 < ν[|B j] (Iio 0) := fun j ↦ by
    rw [cond_apply (hBm j)]; exact ENNReal.mul_pos (hinv j) (hB2 j).ne'
  -- real logarithms of the probabilities `P(|Y| ≤ k)`
  have hq : ∀ j, ∃ q : ℝ, ENNReal.log (ν (B j)) = q := fun j ↦
    ⟨_, ENNReal.log_pos_real (hB0 j) (measure_ne_top _ _)⟩
  choose q hq using hq
  let l : ℕ → ℝ → EReal := fun j ↦ cut ν (K1 + K2 + j)
  have hl : ∀ j t, l j t = (q j : EReal) + logMoment id (ν[|B j]) t := fun j t ↦ by
    rw [← hq]; exact cut_eq (hB0 j) t
  -- the lower limit is at least the smallest value `c_k` of `ℓ_k`
  have hck : ∀ j, ∃ t, (∀ u, l j t ≤ l j u) ∧ l j t ≤ expGrowthInf (near ν δ) := by
    intro j
    obtain ⟨t, ht⟩ := exists_min (ν := ν[|B j]) (hc1 j) (hc2 j)
    refine ⟨t, fun u ↦ by rw [hl, hl]; exact add_le_add le_rfl (ht u), ?_⟩
    have h4 := star_bounded (ν := ν[|B j]) (K := ((K1 + K2 + j : ℕ) : ℝ))
      (ae_cond_mem (hBm j)) (hc1 j) (hc2 j) hδ
    calc l j t = ENNReal.log (ν (B j)) + logMoment id (ν[|B j]) t := by rw [hl, hq]
      _ ≤ expGrowthInf (fun n ↦ ν (B j) ^ n) + expGrowthInf (near (ν[|B j]) δ) := by
          rw [expGrowthInf_pow]
          exact add_le_add le_rfl ((le_iInf ht).trans h4)
      _ ≤ expGrowthInf ((fun n ↦ ν (B j) ^ n) * near (ν[|B j]) δ) := le_expGrowthInf_mul
      _ ≤ _ := expGrowthInf_monotone fun n ↦ pow_mul_near_cond_le (hB0 j) δ n
  choose tm htm htm' using hck
  -- the limit `c` of the numbers `c_k`
  set c : EReal := ⨆ j, l j (tm j) with hc
  have hcle : c ≤ expGrowthInf (near ν δ) := iSup_le htm'
  have hc0 : c ≤ 0 := iSup_le fun j ↦ (htm j 0).trans (by
    change ENNReal.log _ ≤ 0
    simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, ENNReal.log_le_zero_iff,
      lintegral_const, one_mul]
    simpa using prob_le_one)
  have hcbot : c ≠ ⊥ := by
    refine ne_bot_of_le_ne_bot ?_ (le_iSup (fun j ↦ l j (tm j)) 0)
    rw [hl, Ne, EReal.add_eq_bot_iff, not_or]
    exact ⟨EReal.coe_ne_bot _, logMoment_ne_bot aemeasurable_id _⟩
  obtain ⟨c', hc'⟩ := (top_or_real hcbot).resolve_left
    (ne_top_of_le_ne_top EReal.zero_ne_top hc0)
  -- the sets `T_k`
  have hTeq : ∀ j,
      {t | l j t ≤ c'} = {t | logMoment id (ν[|B j]) t ≤ ((c' - q j : ℝ) : EReal)} := by
    intro j
    ext t
    change l j t ≤ c' ↔ logMoment id (ν[|B j]) t ≤ ((c' - q j : ℝ) : EReal)
    rw [hl]
    rcases top_or_real (logMoment_ne_bot (P := ν[|B j]) aemeasurable_id t) with h | ⟨v, h⟩
    · rw [h, EReal.coe_add_top]; simp [-EReal.coe_sub]
    · rw [h, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith
  have hTc : ∀ j, IsCompact {t | l j t ≤ c'} := fun j ↦ by
    rw [hTeq]; exact sublevel_compact (hc1 j) (hc2 j) _
  have hmono : ∀ j t, l j t ≤ l (j + 1) t := fun j t ↦ by
    refine ENNReal.log_le_log (lintegral_mono_set (Icc_subset_Icc ?_ ?_))
    · exact neg_le_neg (by exact_mod_cast (by omega))
    · exact_mod_cast (by omega)
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun j ↦ {t | l j t ≤ c'}) (fun j t (ht : l (j + 1) t ≤ c') ↦ (hmono j t).trans ht)
    (fun j ↦ ⟨tm j, show l j (tm j) ≤ c' by
      rw [← hc']; exact le_iSup (fun j ↦ l j (tm j)) j⟩) (hTc 0) fun j ↦ (hTc j).isClosed
  have ht : ∀ j, l j t ≤ c' := fun j ↦ mem_iInter.1 ht j
  -- monotone convergence at the common point
  refine (iInf_le _ t).trans (le_trans ?_ hcle)
  rw [hc', logMoment_le_iff]
  have hU : ⋃ j, B j = univ := eq_univ_of_forall fun y ↦ by
    obtain ⟨j, hj⟩ := exists_nat_ge |y|
    refine mem_iUnion.2 ⟨j, abs_le.1 (hj.trans ?_)⟩
    exact_mod_cast (by omega)
  have hdir : Monotone B := fun i j hij ↦ Icc_subset_Icc
    (neg_le_neg (by exact_mod_cast (by omega))) (by exact_mod_cast (by omega))
  rw [← setLIntegral_univ, ← hU, setLIntegral_iUnion_of_directed _ hdir.directed_le]
  refine iSup_le fun j ↦ ?_
  have := EReal.exp_monotone (ht j)
  rwa [EReal.exp_coe, show l j t = ENNReal.log _ from rfl, ENNReal.exp_log] at this

/-! ### Step 6: variables with values on one side -/

/-- For `Y ≥ 0` (sign `σ = 1`) or `Y ≤ 0` (sign `σ = -1`) the exponential moments tend to
`P(Y = 0)`, by dominated convergence, and all `n` variables are `0` with probability
`P(Y = 0) ^ n`. -/
lemma star_one_sided {σ : ℝ} (hσ : σ ≠ 0) (h : ∀ᵐ y ∂ν, 0 ≤ σ * y) {δ : ℝ} (hδ : 0 < δ) :
    ⨅ t, logMoment id ν t ≤ expGrowthInf (near ν δ) := by
  have hlim : Tendsto (fun k : ℕ ↦ ∫⁻ y, ENNReal.ofReal (Real.exp (-(k * σ) * y)) ∂ν) atTop
      (𝓝 (ν {0})) := by
    have e : ν {0} = ∫⁻ y, ({0} : Set ℝ).indicator (fun _ ↦ 1) y ∂ν := by
      rw [lintegral_indicator (measurableSet_singleton _)]; simp
    rw [e]
    refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1) (fun k ↦ by fun_prop)
      (fun k ↦ ?_) (by simp) ?_
    · filter_upwards [h] with y hy
      rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
      have : 0 ≤ (k : ℝ) * (σ * y) := by positivity
      linarith
    · filter_upwards [h] with y hy
      by_cases hy0 : y = 0
      · simp [hy0]
      · rw [indicator_of_notMem (by simpa using hy0)]
        have hpos : 0 < σ * y := lt_of_le_of_ne hy (mul_ne_zero hσ hy0).symm
        have h1 : Tendsto (fun k : ℕ ↦ -(k * σ) * y) atTop atBot := by
          have := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hpos
          refine (tendsto_neg_atTop_atBot.comp this).congr fun k ↦ ?_
          simp only [Function.comp]; ring
        have h2 := ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp h1)
        simpa using h2
  have h1 : ⨅ t, logMoment id ν t ≤ ENNReal.log (ν {0}) :=
    ge_of_tendsto ((ENNReal.continuous_log.tendsto _).comp hlim)
      (Eventually.of_forall fun k ↦ iInf_le _ (-(k * σ)))
  refine h1.trans ?_
  rw [← expGrowthInf_pow]
  refine expGrowthInf_monotone fun n ↦ ?_
  calc ν {0} ^ n = (Measure.pi fun _ : Fin n ↦ ν) (univ.pi fun _ ↦ {0}) := by
        rw [Measure.pi_pi]; simp
    _ ≤ near ν δ n := measure_mono fun z hz ↦ by
        have : ∀ i, z i = 0 := fun i ↦ hz i (mem_univ i)
        change |(∑ i, z i) / n| < δ
        simpa [this] using hδ

/-- The inequality `(*)` for every law on the line: the three cases of Steps 4 to 6. -/
lemma star {δ : ℝ} (hδ : 0 < δ) : ⨅ t, logMoment id ν t ≤ expGrowthInf (near ν δ) := by
  rcases eq_or_ne (ν (Iio 0)) 0 with h | h
  · refine star_one_sided one_ne_zero ?_ hδ
    have : ∀ᵐ y ∂ν, y ∉ Iio (0 : ℝ) := measure_eq_zero_iff_ae_notMem.1 h
    filter_upwards [this] with y hy
    simpa using hy
  rcases eq_or_ne (ν (Ioi 0)) 0 with h' | h'
  · refine star_one_sided (σ := -1) (by norm_num) ?_ hδ
    have : ∀ᵐ y ∂ν, y ∉ Ioi (0 : ℝ) := measure_eq_zero_iff_ae_notMem.1 h'
    filter_upwards [this] with y hy
    have : y ≤ 0 := by simpa using hy
    linarith
  exact star_two_sided (pos_iff_ne_zero.2 h') (pos_iff_ne_zero.2 h) hδ

end Star

/-! ### Scaling the transform -/

lemma mul_le_coe_iff {n : ℕ} (hn : 0 < n) (a : EReal) (c : ℝ) :
    (n : EReal) * a ≤ c ↔ a ≤ ((c / n : ℝ) : EReal) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change ((n : ℝ) : EReal) * a ≤ c ↔ _
  induction a with
  | bot => simp [EReal.coe_mul_bot_of_pos hn', -EReal.coe_natCast]
  | top => simp [EReal.coe_mul_top_of_pos hn', -EReal.coe_natCast]
  | coe v => rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, le_div_iff₀' hn']

lemma coe_le_mul_iff {n : ℕ} (hn : 0 < n) (a : EReal) (c : ℝ) :
    (c : EReal) ≤ (n : EReal) * a ↔ ((c / n : ℝ) : EReal) ≤ a := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  change _ ≤ ((n : ℝ) : EReal) * a ↔ _
  induction a with
  | bot => simp [EReal.coe_mul_bot_of_pos hn', -EReal.coe_natCast]
  | top => simp [EReal.coe_mul_top_of_pos hn', -EReal.coe_natCast]
  | coe v => rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, div_le_iff₀' hn']

/-- `sup_t (t n x - n f(t)) = n sup_t (t x - f(t))`. -/
lemma transform_scale (f : ℝ → EReal) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    transform (fun t ↦ (n : EReal) * f t) (n * x) = (n : EReal) * transform f x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ∀ c : ℝ, transform (fun t ↦ (n : EReal) * f t) (n * x) ≤ c ↔
      (n : EReal) * transform f x ≤ c := by
    intro c
    rw [mul_le_coe_iff hn, transform_le_iff, transform_le_iff]
    refine forall_congr' fun t ↦ ?_
    rw [coe_le_mul_iff hn]
    have : (t * (n * x) - c) / n = t * x - c / n := by field_simp
    rw [this]
  exact le_antisymm (EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ (key c).2 hc.le)
    (EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ (key c).1 hc.le)

/-! ### Independent variables with the same law -/

section Variables

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : Ω' → ℝ} {Xs : ℕ → Ω → ℝ}

/-- The mean `M_n` of the first `n` variables. -/
noncomputable def avg (Xs : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := (∑ i ∈ Finset.range n, Xs i ω) / n

omit [IsProbabilityMeasure P] [IsProbabilityMeasure P'] in
/-- The joint law of `n` of the variables, after a map `u`, is a product measure. -/
lemma joint_law (hind : iIndepFun Xs P) (hid : ∀ i, IdentDistrib (Xs i) X P P') {u : ℝ → ℝ}
    (hu : Measurable u) (n : ℕ) :
    P.map (fun ω (i : Fin n) ↦ u (Xs i ω)) = Measure.pi fun _ : Fin n ↦ P'.map (u ∘ X) := by
  have h1 : iIndepFun (fun (i : Fin n) ω ↦ u (Xs i ω)) P :=
    (hind.precomp Fin.val_injective).comp (fun _ ↦ u) fun _ ↦ hu
  have hae : ∀ i : Fin n, AEMeasurable (fun ω ↦ u (Xs i ω)) P := fun i ↦
    hu.comp_aemeasurable (hid i).aemeasurable_fst
  rw [h1.map_fun_eq_pi_map hae]
  congr 1
  ext i : 1
  exact ((hid i).comp hu).map_eq

omit [IsProbabilityMeasure P] [IsProbabilityMeasure P'] in
lemma aemeasurable_joint (hid : ∀ i, IdentDistrib (Xs i) X P P') {u : ℝ → ℝ} (hu : Measurable u)
    (n : ℕ) : AEMeasurable (fun ω (i : Fin n) ↦ u (Xs i ω)) P :=
  AEMeasurable.of_eval fun i ↦ hu.comp_aemeasurable (hid i).aemeasurable_fst

omit [IsProbabilityMeasure P] [IsProbabilityMeasure P'] in
lemma aemeasurable_avg (hid : ∀ i, IdentDistrib (Xs i) X P P') (n : ℕ) :
    AEMeasurable (avg Xs n) P := by
  unfold avg
  exact (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hid i).aemeasurable_fst).div_const _

omit [IsProbabilityMeasure P] in
/-- By independence `ln E(exp (t (X_1 + ⋯ + X_n))) = n Λ(t)`. -/
lemma logMoment_sum (hind : iIndepFun Xs P) (hid : ∀ i, IdentDistrib (Xs i) X P P') (n : ℕ)
    (t : ℝ) : logMoment (fun ω ↦ ∑ i ∈ Finset.range n, Xs i ω) P t
      = (n : EReal) * logMoment X P' t := by
  have hX : AEMeasurable X P' := (hid 0).aemeasurable_snd
  have : IsProbabilityMeasure (P'.map X) := inferInstance
  rw [logMoment, logMoment, ← ENNReal.log_pow]
  congr 1
  have e : ∀ ω, ENNReal.ofReal (Real.exp (t * ∑ i ∈ Finset.range n, Xs i ω))
      = (fun z : Fin n → ℝ ↦ ∏ i, ENNReal.ofReal (Real.exp (t * z i))) (fun i ↦ id (Xs i ω)) := by
    intro ω
    simp only [id]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
      ← Finset.mul_sum, Finset.sum_range]
  have hind' : iIndepFun (fun (i : Fin n) (z : Fin n → ℝ) ↦ ENNReal.ofReal (Real.exp (t * z i)))
      (Measure.pi fun _ : Fin n ↦ P'.map X) :=
    iIndepFun_pi (X := fun _ y ↦ ENNReal.ofReal (Real.exp (t * y))) fun i ↦ by fun_prop
  rw [lintegral_congr e, ← lintegral_map'
    (f := fun z : Fin n → ℝ ↦ ∏ i, ENNReal.ofReal (Real.exp (t * z i)))
    (Measurable.aemeasurable (by fun_prop)) (aemeasurable_joint hid measurable_id n),
    joint_law hind hid measurable_id n, Function.id_comp,
    lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind' fun i ↦ by fun_prop]
  have h1 : ∀ i : Fin n, ∫⁻ z : Fin n → ℝ, ENNReal.ofReal (Real.exp (t * z i))
      ∂(Measure.pi fun _ : Fin n ↦ P'.map X) = ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P' := by
    intro i
    rw [(measurePreserving_eval (fun _ : Fin n ↦ P'.map X) i).lintegral_comp
      (f := fun y ↦ ENNReal.ofReal (Real.exp (t * y))) (by fun_prop),
      lintegral_map' (by fun_prop) hX]
  rw [Finset.prod_congr rfl fun i _ ↦ h1 i]
  simp

/-- Step 1. Part (a): Chernoff's bound for the sum at the point `n x`. -/
lemma partA (hind : iIndepFun Xs P) (hid : ∀ i, IdentDistrib (Xs i) X P P') {τ : ℝ} (hτ : 0 < τ)
    (hfin : ∀ t, |t| < τ → logMoment X P' t < ⊤) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (∫ ω, X ω ∂P' ≤ x → P {ω | x ≤ avg Xs n ω} ≤ EReal.exp (-((n : EReal) * rate X P' x))) ∧
    (x ≤ ∫ ω, X ω ∂P' → P {ω | avg Xs n ω ≤ x} ≤ EReal.exp (-((n : EReal) * rate X P' x))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hX : AEMeasurable X P' := (hid 0).aemeasurable_snd
  set S : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range n, Xs i ω with hS
  have hSm : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hid i).aemeasurable_fst
  have hΛ : logMoment S P = fun t ↦ (n : EReal) * logMoment X P' t :=
    funext fun t ↦ logMoment_sum hind hid n t
  have hint : Integrable X P' := (rateFunction hX hτ hfin).1
  have hmean : ∫ ω, S ω ∂P = n * ∫ ω, X ω ∂P' := by
    rw [hS, integral_finsetSum _ fun i _ ↦ (hid i).integrable_iff.2 hint,
      Finset.sum_congr rfl fun i _ ↦ (hid i).integral_eq]
    simp
  have hrate : rate S P (n * x) = (n : EReal) * rate X P' x := by
    rw [rate, hΛ, transform_scale _ hn]; rfl
  have hfinS : ∀ t, |t| < τ → logMoment S P t < ⊤ := fun t ht ↦ by
    obtain ⟨v, hv⟩ := (top_or_real (logMoment_ne_bot hX t)).resolve_left (hfin t ht).ne
    rw [logMoment_sum hind hid, hv]
    change ((n : ℝ) : EReal) * v < ⊤
    rw [← EReal.coe_mul]; exact EReal.coe_lt_top _
  obtain ⟨-, -, -, -, h1, h2⟩ := rateFunction hSm hτ hfinS
  rw [← hrate]
  constructor
  · intro hx
    have hsub : {ω | x ≤ avg Xs n ω} ⊆ {ω | n * x ≤ S ω} := fun ω (hω : x ≤ S ω / n) ↦
      (le_div_iff₀' hn').1 hω
    exact (measure_mono hsub).trans (h1 (n * x) (by rw [hmean]; gcongr))
  · intro hx
    have hsub : {ω | avg Xs n ω ≤ x} ⊆ {ω | S ω ≤ n * x} := fun ω (hω : S ω / n ≤ x) ↦
      (div_le_iff₀' hn').1 hω
    exact (measure_mono hsub).trans (h2 (n * x) (by rw [hmean]; gcongr))

omit [IsProbabilityMeasure P] in
/-- Step 3. The condition (L) at one point, by `(*)` for the law of `X - y`. -/
lemma lower_point (hind : iIndepFun Xs P) (hid : ∀ i, IdentDistrib (Xs i) X P P') {G : Set ℝ}
    (hG : IsOpen G) {y : ℝ} (hy : y ∈ G) :
    -rate X P' y ≤ expGrowthInf fun n ↦ P.map (avg Xs n) G := by
  have hX : AEMeasurable X P' := (hid 0).aemeasurable_snd
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hG y hy
  have hu : Measurable fun v : ℝ ↦ v - y := measurable_id.sub_const y
  set ν := P'.map ((fun v : ℝ ↦ v - y) ∘ X) with hν
  have hνp : IsProbabilityMeasure ν := inferInstance
  -- `ln E(exp (t Y)) = Λ(t) - t y`
  have h1 : ∀ t, logMoment id ν t = logMoment X P' t - ((t * y : ℝ) : EReal) := by
    intro t
    have e : ∫⁻ v, ENNReal.ofReal (Real.exp (t * id v)) ∂ν
        = (∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂P')
          * ENNReal.ofReal (Real.exp (-(t * y))) := by
      rw [hν, lintegral_map' (by fun_prop) (hu.comp_aemeasurable hX),
        ← lintegral_mul_const'' _ (by fun_prop)]
      refine lintegral_congr fun ω ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp only [id, Function.comp]
      ring_nf
    rw [logMoment, e, ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos (Real.exp_pos _),
      Real.log_exp, EReal.coe_neg, sub_eq_add_neg]
    rfl
  have h2 : -rate X P' y ≤ ⨅ t, logMoment id ν t := le_iInf fun t ↦ by
    rw [h1, EReal.neg_le, EReal.neg_sub (Or.inr (EReal.coe_ne_bot _))
      (Or.inr (EReal.coe_ne_top _)), add_comm, ← sub_eq_add_neg]
    exact le_transform _ y t
  refine (h2.trans (star hδ)).trans (expGrowthInf_eventually_monotone ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [near, ← joint_law hind hid hu n, Measure.map_apply_of_aemeasurable
    (aemeasurable_joint hid hu n) (measurableSet_near δ n),
    Measure.map_apply_of_aemeasurable (aemeasurable_avg hid n) hG.measurableSet]
  refine measure_mono fun ω hω ↦ hball ?_
  have hω' : |(∑ i : Fin n, (Xs i ω - y)) / n| < δ := hω
  rw [Metric.mem_ball, Real.dist_eq, avg, Finset.sum_range]
  convert hω' using 2
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- prob.deviations.cramer.proof. Let `Xs 0, Xs 1, …` be independent with the law of `X`, and let
`Λ = logMoment X P'` be finite near `0`. With `m = E(X)`, the rate function `I = rate X P'` and the
means `M_n = avg Xs n` the parts (a), (b) and (c) of Cramér's theorem hold. -/
theorem cramer (hind : iIndepFun Xs P) (hid : ∀ i, IdentDistrib (Xs i) X P P') {τ : ℝ}
    (hτ : 0 < τ) (hfin : ∀ t, |t| < τ → logMoment X P' t < ⊤) :
    -- (a)
    (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      (∫ ω, X ω ∂P' ≤ x → P {ω | x ≤ avg Xs n ω} ≤ EReal.exp (-((n : EReal) * rate X P' x))) ∧
      (x ≤ ∫ ω, X ω ∂P' → P {ω | avg Xs n ω ≤ x} ≤ EReal.exp (-((n : EReal) * rate X P' x)))) ∧
    -- (b)
    (LDP (fun n ↦ P.map (avg Xs n)) (rate X P') ∧ IsGoodRateFunction (rate X P')) ∧
    -- (c)
    ∀ x : ℝ, ∫ ω, X ω ∂P' ≤ x → 0 < P' {ω | x < X ω} →
      Tendsto (fun n : ℕ ↦ (((1 : ℝ) / n : ℝ) : EReal) * ENNReal.log (P {ω | x ≤ avg Xs n ω}))
        atTop (𝓝 (-rate X P' x)) ∧ rate X P' x < ⊤ := by
  have hX : AEMeasurable X P' := (hid 0).aemeasurable_snd
  have hA := fun (n : ℕ) (hn : 1 ≤ n) (x : ℝ) ↦ partA (P := P) hind hid hτ hfin hn x
  obtain ⟨-, -, ⟨hconv, hnonneg, hcomp, hzero, -⟩, ⟨hright, -⟩, -⟩ := rateFunction hX hτ hfin
  set m := ∫ ω, X ω ∂P' with hm
  set I := rate X P' with hI
  have hgood : IsGoodRateFunction I :=
    ⟨⟨hnonneg, fun c _ ↦ (hcomp c).isClosed⟩, fun c _ ↦ hcomp c⟩
  have hpm : ∀ n, IsProbabilityMeasure (P.map (avg Xs n)) := fun n ↦ inferInstance
  have hmap : ∀ (n : ℕ) {A : Set ℝ}, MeasurableSet A →
      P.map (avg Xs n) A = P {ω | avg Xs n ω ∈ A} := fun n A hA' ↦
    Measure.map_apply_of_aemeasurable (aemeasurable_avg hid n) hA'
  -- Step 2 for the half lines
  have hU1 : ∀ x, m ≤ x → expGrowthSup (fun n ↦ P.map (avg Xs n) (Ici x)) ≤ -I x := by
    intro x hx
    refine Eventually.expGrowthSup_le ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hmap n measurableSet_Ici, EReal.neg_mul, mul_comm (I x)]
    exact (hA n hn x).1 hx
  have hU2 : ∀ x, x ≤ m → expGrowthSup (fun n ↦ P.map (avg Xs n) (Iic x)) ≤ -I x := by
    intro x hx
    refine Eventually.expGrowthSup_le ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hmap n measurableSet_Iic, EReal.neg_mul, mul_comm (I x)]
    exact (hA n hn x).2 hx
  -- Steps 2, 3 and 7
  have hLDP : LDP (fun n ↦ P.map (avg Xs n)) I :=
    ⟨hgood.toIsRateFunction,
      fun F hF ↦ upper_of_halfLines _ ((hzero m).2 rfl) hU1 hU2 hF,
      fun G hG ↦ lower_of_points fun y hy ↦ lower_point hind hid hG hy⟩
  refine ⟨hA, ⟨hLDP, hgood⟩, fun x hx hpos ↦ ?_⟩
  -- Step 8
  obtain ⟨x', hxx', hpos'⟩ : ∃ x' > x, 0 < P' {ω | x' ≤ X ω} := by
    by_contra! h
    refine hpos.ne' (measure_mono_null (fun ω (hω : x < X ω) ↦ ?_)
      (measure_iUnion_null fun k : ℕ ↦ le_antisymm (h (x + 1 / ((k : ℝ) + 1))
        (lt_add_of_pos_right _ (by positivity))) zero_le))
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hω)
    refine mem_iUnion.2 ⟨k, ?_⟩
    change x + 1 / ((k : ℝ) + 1) ≤ X ω
    linarith
  have hbotI : ∀ z, I z ≠ ⊥ := fun z h ↦ by simpa [h] using hnonneg z
  have hI' : I x' ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := -ENNReal.log (P' {ω | x' ≤ X ω})) ?_ ?_
    · rw [ENNReal.log_pos_real hpos'.ne' (measure_ne_top _ _), ← EReal.coe_neg]
      exact EReal.coe_ne_top _
    · rw [hright x' (hx.trans hxx'.le)]
      exact iSup₂_le fun t ht ↦ chernoff_right hX x' ht
  obtain ⟨i', hi'⟩ := (top_or_real (hbotI x')).resolve_left hI'
  have hcv := (isConvex_iff hbotI).1 hconv
  -- `x` lies in `[m, x']`, so `I x` is finite
  have hIx : I x ≠ ⊤ := by
    rcases hx.eq_or_lt with h | h
    · rw [(hzero x).2 h.symm]; simp
    · have h1 := hcv m x' ((x - m) / (x' - m)) 0 i' (div_pos (by linarith) (by linarith))
        ((div_lt_one (by linarith)).2 (by linarith)) (by rw [(hzero m).2 rfl]; simp) hi'.le
      have hne : x' - m ≠ 0 := by linarith
      have e : (1 - (x - m) / (x' - m)) * m + (x - m) / (x' - m) * x' = x := by
        field_simp; ring
      rw [e] at h1
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h1
  have hlow : -I x ≤ expGrowthInf (fun n ↦ P.map (avg Xs n) (Ici x)) := by
    refine neg_le_of_segment hbotI hconv hIx hI' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with l hl
    have hmem : (1 - l) * x + l * x' ∈ Ioi x := by
      have h2 : (1 - l) * x + l * x' = x + l * (x' - x) := by ring
      rw [h2]
      exact lt_add_of_pos_right _ (mul_pos hl.1 (sub_pos.2 hxx'))
    exact (lower_point hind hid isOpen_Ioi hmem).trans
      (expGrowthInf_monotone fun n ↦ measure_mono Ioi_subset_Ici_self)
  refine ⟨?_, lt_top_iff_ne_top.2 hIx⟩
  have := tendsto_of_expGrowth hlow (hU1 x hx)
  simpa only [hmap _ measurableSet_Ici, mem_Ici] using this

/-- Part (c) of Cramér's theorem applied to the variables `-X_i`, whose rate function is
`x ↦ I(-x)`. -/
theorem cramer_left (hind : iIndepFun Xs P) (hid : ∀ i, IdentDistrib (Xs i) X P P') {τ : ℝ}
    (hτ : 0 < τ) (hfin : ∀ t, |t| < τ → logMoment X P' t < ⊤) {x : ℝ}
    (hx : x ≤ ∫ ω, X ω ∂P') (hpos : 0 < P' {ω | X ω < x}) :
    Tendsto (fun n : ℕ ↦ (((1 : ℝ) / n : ℝ) : EReal) * ENNReal.log (P {ω | avg Xs n ω ≤ x}))
      atTop (𝓝 (-rate X P' x)) := by
  have hr : rate (fun ω ↦ -X ω) P' (-x) = rate X P' x := by
    simp only [rate, transform, logMoment_neg]
    refine (Equiv.neg ℝ).iSup_congr fun t ↦ ?_
    simp
  have h := (cramer (P := P) (Xs := fun i ω ↦ -Xs i ω) (X := fun ω ↦ -X ω)
    (hind.comp (fun _ v ↦ -v) fun _ ↦ measurable_neg)
    (fun i ↦ (hid i).comp measurable_neg) hτ
    (fun t ht ↦ by rw [logMoment_neg]; exact hfin _ (by rwa [abs_neg]))).2.2 (-x)
    (by rw [integral_neg]; linarith) (by simpa using hpos)
  rw [hr] at h
  refine h.1.congr fun n ↦ ?_
  congr 3
  ext ω
  change -x ≤ avg (fun i ω ↦ -Xs i ω) n ω ↔ avg Xs n ω ≤ x
  simp only [avg, Finset.sum_neg_distrib, neg_div, neg_le_neg_iff]

end Variables

end Arche.Lessons.LargeDeviations.Cramer

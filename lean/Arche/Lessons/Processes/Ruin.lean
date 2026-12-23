import Arche.Lessons.Processes.Girsanov
import Arche.Lessons.Processes.Poisson
import Arche.Lessons.Brownian.Reflection

/-!
Certificate for `x.prob.processes.ruin.solution`: the probability that Brownian motion with a drift
downwards ever reaches a positive level, by the change of the drift and a new start.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Processes.Ruin
open Brownian Brownian.Shared Brownian.StoppingTimes Brownian.Reflection Brownian.Restart Girsanov

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} {B W : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {a c : ℝ}

/-! ### The distribution of Brownian motion on `[0, T]` -/

/-- Two Brownian motions on `[0, T]` have the same distribution on the paths: the values at finitely
many times are sums of independent increments. -/
theorem law_on [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : IsBrownianOn T B P)
    (h' : IsBrownianOn T W Q) :
    P.map (fun ω (t : Iic T) => B t ω) = Q.map fun ω (t : Iic T) => W t ω := by
  classical
  refine Vector.process_law_eq (X := fun t : Iic T => B t) (Y := fun t : Iic T => W t)
    (fun t => h.measurable _ t.2) (fun t => h'.measurable _ t.2) fun I => ?_
  let F : Finset ℝ≥0 := insert 0 (I.image Subtype.val)
  obtain ⟨m, hm⟩ : ∃ m, F.card = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem (Finset.mem_insert_self _ _))
  let t : Fin (m + 1) → ℝ≥0 := F.orderEmbOfFin hm
  have tmono : StrictMono t := (F.orderEmbOfFin hm).strictMono
  have hr (x : ℝ≥0) (hx : x ∈ F) : ∃ k, t k = x := by
    have : x ∈ Set.range (F.orderEmbOfFin hm) := by rw [F.range_orderEmbOfFin]; exact hx
    exact this
  have hF (k) : t k ≤ T := by
    have := F.orderEmbOfFin_mem hm k
    simp only [F, Finset.mem_insert, Finset.mem_image] at this
    rcases this with e | ⟨x, -, e⟩
    · exact e.le.trans zero_le
    · exact e.symm.le.trans x.2
  have t0 : t 0 = 0 := by
    obtain ⟨k, hk⟩ := hr 0 (by simp [F])
    exact le_antisymm (hk ▸ tmono.monotone (Fin.zero_le k)) zero_le
  choose k hk using fun i : I => hr i.1.1
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.2))
  let g : (Fin m → ℝ) → I → ℝ := fun x i => ∑ j, if j.castSucc < k i then x j else 0
  have mg : Measurable g := measurable_pi_iff.2 fun i => Finset.measurable_fun_sum _ fun j _ => by
    split_ifs <;> fun_prop
  -- the same formula for both motions
  have key {R : Measure Ω} [IsProbabilityMeasure R] {V : ℝ≥0 → Ω → ℝ} (hV : IsBrownianOn T V R) :
      R.map (fun ω (i : I) => V i ω) =
        (Measure.pi fun j : Fin m => gaussianReal 0 (t j.succ - t j.castSucc)).map g := by
    have md (j : Fin m) : Measurable fun ω => V (t j.succ) ω - V (t j.castSucc) ω :=
      (hV.measurable _ (hF _)).sub (hV.measurable _ (hF _))
    rw [← (Poisson.indep_iff (fun j => (md j).aemeasurable) _).1 (hV.increments m t t0 tmono (hF _)),
      Measure.map_map mg (measurable_pi_iff.2 md)]
    congr 1
    ext ω i
    have := IsBrownian.telescope (fun j => V (t j) ω) (k i)
    simp only [Function.comp_apply, g]
    rw [this, hk, t0, hV.zero, sub_zero]
  exact (key h).trans (key h').symm

/-- The event that a path with the drift `-c` reaches `a` in `[0, T]`, seen at the times of a
countable set `D`. -/
def level (T : ℝ≥0) (a c : ℝ) (D : Set (Iic T)) : Set (Iic T → ℝ) :=
  ⋂ k : ℕ, ⋃ d ∈ D, {x | a - 1 / (k + 1) < x d - c * d}

theorem measurableSet_level {D : Set (Iic T)} (hD : D.Countable) :
    MeasurableSet (level T a c D) :=
  .iInter fun _ => .biUnion hD fun d _ =>
    measurableSet_lt measurable_const ((measurable_pi_apply d).sub_const _)

theorem mem_level {D : Set (Iic T)} (hD : Dense D) {w : ℝ≥0 → ℝ} (hw : ContinuousOn w (Iic T)) :
    (fun t : Iic T => w t) ∈ level T a c D ↔ ∃ t ≤ T, a ≤ w t - c * t := by
  have hc : Continuous fun t : Iic T => w t - c * t :=
    hw.domRestrict.sub (continuous_const.mul (NNReal.continuous_coe.comp continuous_subtypeVal))
  have : CompactSpace (Iic T) := isCompact_iff_compactSpace.1 (compact_Iic T)
  have : Nonempty (Iic T) := ⟨⟨0, mem_Iic.2 zero_le⟩⟩
  simp only [level, mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · intro H
    obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
    refine ⟨t, t.2, le_of_forall_pos_lt_add fun ε hε => ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨d, -, hd⟩ := H k
    have := ht (mem_univ d)
    simp only [mem_ofPred_eq] at this
    linarith
  · rintro ⟨t, ht, h⟩ k
    have pos : (0 : ℝ) < 1 / (k + 1) := by positivity
    obtain ⟨d, h1, h2⟩ := hD.exists_mem_open (isOpen_Ioi.preimage hc)
      ⟨⟨t, ht⟩, show a - 1 / ((k : ℝ) + 1) < w t - c * t by linarith⟩
    exact ⟨d, h1, h2⟩

/-! ### Step 1: the density -/

/-- `P(τ' ≤ T) = E(1_{τ ≤ T} D_T)`: the motion `B_t + 2ct` is a Brownian motion on `[0, T]` for the
probability with the density `D_T = e^{-2c B_T - 2c² T}`. -/
theorem change (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) (T : ℝ≥0) (a c : ℝ) :
    P {ω | ∃ t ≤ T, a ≤ B t ω - c * t} =
      drifted P (-2 * c) T B {ω | ∃ t ≤ T, a ≤ B t ω + c * t} := by
  have := h.isProbabilityMeasure
  have hT := restrict h T
  have := Girsanov.isProbabilityMeasure hT (-2 * c)
  have hW := Girsanov.brownian hT (-2 * c)
  obtain ⟨D, cD, dD⟩ := TopologicalSpace.exists_countable_dense (Iic T)
  have e := congrFun (congrArg DFunLike.coe (law_on hT hW)) (level T a c D)
  rw [Measure.map_apply (measurable_pi_iff.2 fun t : Iic T => h.measurable _)
      (measurableSet_level cD),
    Measure.map_apply (measurable_pi_iff.2 fun t : Iic T => hW.measurable _ t.2)
      (measurableSet_level cD)] at e
  convert e using 2
  · ext ω
    exact (mem_level dD (hc ω).continuousOn).symm
  · ext ω
    have cW : Continuous fun t : ℝ≥0 => B t ω - -2 * c * t :=
      (hc ω).sub (continuous_const.mul NNReal.continuous_coe)
    refine Iff.trans ?_ (mem_level dD cW.continuousOn).symm
    simp only [mem_ofPred_eq]
    refine exists_congr fun t => and_congr_right fun _ => ?_
    rw [show B t ω - -2 * c * t - c * t = B t ω + c * t by ring]

/-! ### Step 2: the density at the level -/

/-- `τ`: the first time at which `X_t = B_t + ct` is `a`. -/
noncomputable def time (B : ℝ≥0 → Ω → ℝ) (a c : ℝ) (ω : Ω) : ℝ≥0∞ :=
  first {a} 0 fun t => B t ω + c * t

omit [MeasurableSpace Ω] in
theorem continuous_drift (hc : ∀ ω, Continuous fun t => B t ω) (c : ℝ) (ω : Ω) :
    Continuous fun t : ℝ≥0 => B t ω + c * t :=
  (hc ω).add (continuous_const.mul NNReal.continuous_coe)

theorem time_le_iff (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) (ha : 0 < a) (T : ℝ≥0)
    (ω : Ω) : time B a c ω ≤ T ↔ ∃ t ≤ T, a ≤ B t ω + c * t := by
  constructor
  · intro H
    have := first_mem isClosed_singleton (continuous_drift hc c ω) (H.trans_lt ENNReal.coe_lt_top)
    exact ⟨_, toNNReal_le H, (mem_singleton_iff.1 this.2).ge⟩
  · rintro ⟨t, ht, H⟩
    obtain ⟨r, -, hr, e⟩ := exists_eq (continuous_drift hc c ω) (zero_le : 0 ≤ t) (a := a)
      (by simp [h.zero, ha.le]) H
    exact (first_le zero_le e).trans (by exact_mod_cast hr.trans ht)

theorem stopping (hc : ∀ ω, Continuous fun t => B t ω) (a c : ℝ) :
    IsStoppingTime B (time B a c) := fun t ht => by
  have le : past (fun (t : ℝ≥0) ω => B t ω + c * t) t ≤ past B t :=
    iSup_le fun s => ((measurable_past (B := B) s.2).add_const _).comap_le
  exact le _ (isStoppingTime_first (continuous_drift hc c) isClosed_singleton 0 t ht)

/-- `E(e^{-2c B_s - 2c² s}) = 1`. -/
theorem mean_one (h : IsBrownian B P) (c : ℝ) (s : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (factor (-2 * c) s B ω) ∂P = 1 := by
  have := (Girsanov.isProbabilityMeasure (restrict h s) (-2 * c)).measure_univ
  rwa [drifted, withDensity_apply _ .univ, Measure.restrict_univ] at this

/-- `E(1_{τ ≤ T} D_T) = e^{-2ca} P(τ ≤ T)`, by the new start at the time `min(τ, T)`. -/
theorem at_level (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) (a c : ℝ)
    (hT : 0 < T) : drifted P (-2 * c) T B {ω | time B a c ω ≤ T} =
      ENNReal.ofReal (Real.exp (-2 * c * a)) * P {ω | time B a c ω ≤ T} := by
  have := h.isProbabilityMeasure
  have hτ := stopping hc a c
  let σ : Ω → ℝ≥0∞ := fun ω => min (time B a c ω) T
  have hσ : IsStoppingTime B σ := hτ.min (isStoppingTime_const (T : ℝ≥0∞))
  have fσ (ω) : σ ω < ∞ := (min_le_right _ _).trans_lt ENNReal.coe_lt_top
  obtain ⟨hA, ind⟩ := Markov.restart h hc hσ (ae_of_all _ fσ)
  have mσ : Measurable σ := hσ.measurable h.measurable
  have mτ : MeasurableSet {ω | time B a c ω ≤ T} := hτ.measurable h.measurable measurableSet_Iic
  -- the event `τ = T` has the probability `0`
  have e : {ω | time B a c ω ≤ T} =ᵐ[P] {ω | σ ω < T} := by
    rw [eventuallyEqSet_iff]
    filter_upwards [null_point h hT (a - c * T)] with ω hω
    simp only [σ, min_lt_iff, lt_self_iff_false, or_false]
    refine ⟨fun H => lt_of_le_of_ne H fun e => hω ?_, le_of_lt⟩
    have := (first_mem isClosed_singleton (continuous_drift hc c ω)
      (H.trans_lt ENNReal.coe_lt_top)).2
    rw [show first {a} 0 (fun t => B t ω + c * t) = T from e, ENNReal.toNNReal_coe,
      mem_singleton_iff] at this
    linarith
  -- the density as a function of `σ` and of the motion after `σ`
  let K : ℝ≥0∞ × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun p => {s : ℝ≥0∞ | s < T}.indicator
    (fun s => ENNReal.ofReal (Real.exp (-2 * c * a)) * ENNReal.ofReal
      (Real.exp (-2 * c * value (T - s.toNNReal, p.2) - (-2 * c) ^ 2 * (T - s.toNNReal : ℝ≥0) / 2)))
      p.1
  have mK : Measurable K := by
    have m1 : Measurable fun p : ℝ≥0∞ × (ℝ≥0 → ℝ) => T - p.1.toNNReal :=
      measurable_const.sub (ENNReal.measurable_toNNReal.comp measurable_fst)
    have m2 : Measurable fun p : ℝ≥0∞ × (ℝ≥0 → ℝ) => value (T - p.1.toNNReal, p.2) :=
      measurable_value.comp (m1.prodMk measurable_snd)
    refine Measurable.indicator (s := Prod.fst ⁻¹' {s : ℝ≥0∞ | s < T}) ?_
      (measurableSet_Iio.preimage measurable_fst)
    exact ((((m2.const_mul _).sub ((m1.coe_nnreal_real.const_mul _).div_const _)).exp).ennreal_ofReal).const_mul _
  have density (ω : Ω) : {ω | σ ω < T}.indicator (fun ω => ENNReal.ofReal (factor (-2 * c) T B ω)) ω =
      K (σ ω, fun t => after B σ t ω) := by
    by_cases hω : σ ω < T
    · have e1 : σ ω = time B a c ω := min_eq_left (by
        by_contra H
        exact hω.ne (min_eq_right (not_le.1 H).le))
      have hs : (σ ω).toNNReal ≤ T := toNNReal_le hω.le
      have x := (first_mem isClosed_singleton (continuous_drift hc c ω) (e1 ▸ fσ ω)).2
      rw [show first {a} 0 (fun t => B t ω + c * t) = σ ω from e1.symm, mem_singleton_iff] at x
      simp only [K]
      rw [indicator_of_mem (by exact hω), indicator_of_mem (by exact hω),
        value_eq (Markov.continuous_after hc σ ω), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add]
      simp only [after, factor]
      rw [add_tsub_cancel_of_le hs, NNReal.coe_sub hs, ← x]
      congr 2
      ring
    · simp only [K]
      rw [indicator_of_notMem (by exact hω), indicator_of_notMem (by exact hω)]
  have mA : Measurable fun ω t => after B σ t ω := measurable_pi_iff.2 hA.measurable
  have indep : IndepFun σ (fun ω t => after B σ t ω) P :=
    (IndepFun_iff_Indep _ _ _).2
      (indep_of_indep_of_le_left ind (hσ.measurable_pastAt h.measurable).comap_le)
  -- given `σ` the second factor has the mean `1`
  have inner (s : ℝ≥0∞) : ∫⁻ w, K (s, w) ∂P.map (fun ω t => after B σ t ω) =
      {s : ℝ≥0∞ | s < T}.indicator (fun _ => ENNReal.ofReal (Real.exp (-2 * c * a))) s := by
    rw [lintegral_map (f := fun w => K (s, w)) (mK.comp measurable_prodMk_left) mA]
    by_cases hs : s < T
    · simp only [K]
      rw [indicator_of_mem (by exact hs)]
      simp_rw [indicator_of_mem (show s ∈ {s : ℝ≥0∞ | s < T} from hs),
        value_eq (Markov.continuous_after hc σ _)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have := mean_one hA c (T - s.toNNReal)
      simp only [factor] at this
      rw [this, mul_one]
    · simp only [K]
      simp_rw [indicator_of_notMem (show s ∉ {s : ℝ≥0∞ | s < T} from hs)]
      simp
  have mlt : MeasurableSet {ω | σ ω < T} := mσ measurableSet_Iio
  calc drifted P (-2 * c) T B {ω | time B a c ω ≤ T}
      = ∫⁻ ω in {ω | σ ω < T}, ENNReal.ofReal (factor (-2 * c) T B ω) ∂P := by
        rw [drifted, withDensity_apply _ mτ, setLIntegral_congr e]
    _ = ∫⁻ ω, K (σ ω, fun t => after B σ t ω) ∂P := by
        rw [← lintegral_indicator mlt]
        exact lintegral_congr density
    _ = ∫⁻ p, K p ∂(P.map σ).prod (P.map fun ω t => after B σ t ω) := by
        rw [← (indepFun_iff_map_prod_eq_prod_map_map mσ.aemeasurable mA.aemeasurable).1 indep,
          lintegral_map mK (mσ.prodMk mA)]
    _ = ∫⁻ s, {s : ℝ≥0∞ | s < T}.indicator
          (fun _ => ENNReal.ofReal (Real.exp (-2 * c * a))) s ∂P.map σ := by
        rw [lintegral_prod _ mK.aemeasurable]
        exact lintegral_congr inner
    _ = ENNReal.ofReal (Real.exp (-2 * c * a)) * P {ω | time B a c ω ≤ T} := by
        have ms : MeasurableSet {s : ℝ≥0∞ | s < T} := measurableSet_Iio
        rw [lintegral_indicator_const ms, Measure.map_apply mσ ms, measure_congr e]
        rfl

/-! ### Step 3: the limit -/

/-- As `B_t / t → 0`, the motion with the drift `c > 0` reaches `a` almost surely. -/
theorem reached (h : IsBrownian B P) (hc0 : 0 < c) (a : ℝ) :
    ∀ᵐ ω ∂P, ∃ t : ℝ≥0, a ≤ B t ω + c * t := by
  filter_upwards [drift_limit h c] with ω hω
  have h1 := hω.eventually (lt_mem_nhds (half_lt_self hc0))
  have h2 : ∀ᶠ t : ℝ≥0 in atTop, a / (c / 2) ≤ t :=
    (NNReal.tendsto_coe_atTop.2 tendsto_id).eventually_ge_atTop _
  obtain ⟨t, h3, h4, h5⟩ := (h1.and (h2.and (eventually_gt_atTop 0))).exists
  refine ⟨t, ?_⟩
  have h5 : (0 : ℝ) < t := h5
  rw [lt_div_iff₀ h5] at h3
  rw [div_le_iff₀ (by positivity)] at h4
  linarith

theorem limit [IsFiniteMeasure P] (X : ℝ≥0 → Ω → ℝ) (a : ℝ) :
    Tendsto (fun n : ℕ => P {ω | ∃ t ≤ ((n + 1 : ℕ) : ℝ≥0), a ≤ X t ω}) atTop
      (𝓝 (P {ω | ∃ t, a ≤ X t ω})) := by
  have m : Monotone fun n : ℕ => {ω | ∃ t ≤ ((n + 1 : ℕ) : ℝ≥0), a ≤ X t ω} :=
    fun i j hij ω ⟨t, h1, h2⟩ => ⟨t, h1.trans (by gcongr), h2⟩
  have e : {ω | ∃ t, a ≤ X t ω} = ⋃ n : ℕ, {ω | ∃ t ≤ ((n + 1 : ℕ) : ℝ≥0), a ≤ X t ω} := ?_
  · rw [e]
    exact tendsto_measure_iUnion_atTop m
  ext ω
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact ⟨n, t, hn.trans (by simp), ht⟩
  · rintro ⟨n, t, -, ht⟩
    exact ⟨t, ht⟩

/-- **Certificate for `x.prob.processes.ruin.solution`.** Let `B` be a Brownian motion with
continuous paths and `a, c > 0`. Then `P(B_t - ct ≥ a for some t ≥ 0) = e^{-2ac}`. -/
theorem ruin (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) (ha : 0 < a) (hc0 : 0 < c) :
    P.real {ω | ∃ t : ℝ≥0, a ≤ B t ω - c * t} = Real.exp (-2 * a * c) := by
  have := h.isProbabilityMeasure
  have finite (n : ℕ) : P {ω | ∃ t ≤ ((n + 1 : ℕ) : ℝ≥0), a ≤ B t ω - c * t} =
      ENNReal.ofReal (Real.exp (-2 * c * a)) *
        P {ω | ∃ t ≤ ((n + 1 : ℕ) : ℝ≥0), a ≤ B t ω + c * t} := by
    have e : {ω | ∃ t ≤ ((n + 1 : ℕ) : ℝ≥0), a ≤ B t ω + c * t} =
        {ω | time B a c ω ≤ ((n + 1 : ℕ) : ℝ≥0)} := by
      ext ω; exact (time_le_iff h hc ha _ ω).symm
    rw [change h hc, e]
    exact at_level h hc a c (by positivity)
  have one : P {ω | ∃ t : ℝ≥0, a ≤ B t ω + c * t} = 1 := by
    rw [← measure_univ (μ := P)]
    exact measure_congr (eventuallyEqSet_univ.2 (reached h hc0 a))
  have l1 := limit (P := P) (fun t ω => B t ω - c * t) a
  have l2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp (-2 * c * a)))
    (limit (P := P) (fun t ω => B t ω + c * t) a) (Or.inr ENNReal.ofReal_ne_top)
  rw [one, mul_one] at l2
  have := tendsto_nhds_unique (l1.congr finite) l2
  rw [measureReal_def, this, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  congr 1; ring

end Arche.Lessons.Processes.Ruin

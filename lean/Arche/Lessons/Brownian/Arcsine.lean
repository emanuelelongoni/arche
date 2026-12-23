import Arche.Lessons.Brownian.Angle
import Arche.Lessons.Brownian.Stopping

/-! The last zero before time one: `prob.brownian.arcsine.proof`. Step 2 is in `Angle.lean`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Arche.Lessons.Brownian.Arcsine
open Shared StoppingTimes Markov Reflection Stopping Angle Arche.Lessons.Brownian.Vector

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- `L`, the largest `t ≤ 1` with `f(t) = 0`, written as a supremum. -/
noncomputable def lastZero (f : ℝ≥0 → ℝ) : ℝ≥0 := sSup {t | t ≤ 1 ∧ f t = 0}

/-- For a continuous function with `f(0) = 0` it is a maximum. -/
theorem isGreatest_lastZero {f : ℝ≥0 → ℝ} (hf : Continuous f) (h0 : f 0 = 0) :
    IsGreatest {t | t ≤ 1 ∧ f t = 0} (lastZero f) := by
  have hc : IsClosed {t | t ≤ 1 ∧ f t = 0} := isClosed_Iic.inter (isClosed_singleton.preimage hf)
  have hb : BddAbove {t | t ≤ 1 ∧ f t = 0} := ⟨1, fun t ht => ht.1⟩
  exact ⟨hc.csSup_mem ⟨0, zero_le, h0⟩ hb, fun t ht => le_csSup hb ht⟩

theorem lastZero_le_iff {f : ℝ≥0 → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {t : ℝ≥0} :
    lastZero f ≤ t ↔ ∀ s ≤ 1, f s = 0 → s ≤ t :=
  ⟨fun h _ h1 h2 => ((isGreatest_lastZero hf h0).2 ⟨h1, h2⟩).trans h,
    fun h => h _ (isGreatest_lastZero hf h0).1.1 (isGreatest_lastZero hf h0).1.2⟩

/-! ### Step 1 -/

/-- If `f(t) < 0`, then there is no zero in `[t, 1]` if and only if the increments after `t` stay
below `-f(t)`. -/
theorem no_zero_iff {f : ℝ≥0 → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {t : ℝ≥0} (ht : t ≤ 1)
    (h : f t < 0) : lastZero f ≤ t ↔ maxTo (fun s => f (t + s) - f t) (1 - t) < -f t := by
  have hw : Continuous fun s => f (t + s) - f t :=
    (hf.comp (continuous_const.add continuous_id)).sub continuous_const
  rw [lastZero_le_iff hf h0, ← not_le, le_maxTo_iff hw]
  constructor
  · rintro h1 ⟨s, h2, h3⟩
    obtain ⟨r, -, h4, h5⟩ := exists_eq hw (zero_le : 0 ≤ s) (a := -f t) (by simp; linarith) h3
    have h6 : t + r ≤ 1 := (add_le_add_right (h4.trans h2) t).trans (add_tsub_cancel_of_le ht).le
    have h7 := h1 (t + r) h6 (by linarith)
    have h8 : r = 0 := by simpa using h7
    simp only [h8, add_zero] at h5
    linarith
  · intro h1 s h2 h3
    by_contra! h4
    refine h1 ⟨s - t, tsub_le_tsub_right h2 t, ?_⟩
    rw [add_tsub_cancel_of_le h4.le, h3]
    linarith

/-- The maximum has the distribution of the absolute value. -/
theorem law_max (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) {u : ℝ≥0} (hu : 0 < u) :
    P.map (fun ω => maxTo (fun s => B s ω) u) = (gaussianReal 0 u).map fun y => |y| := by
  have := h.isProbabilityMeasure
  have m := measurable_maxTo h.measurable hc u
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) m.aemeasurable).2 ‹_›
  have m2 : Measurable fun ω => |B u ω| := (h.measurable u).norm
  have e : (P.map (B u)).map (fun y => |y|) = P.map fun ω => |B u ω| :=
    Measure.map_map (by fun_prop) (h.measurable u)
  rw [← h.law_pos hu, e]
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [Measure.map_apply m measurableSet_Ici, Measure.map_apply m2 measurableSet_Ici]
  rcases lt_or_ge 0 a with ha | ha
  · exact (max_tail h hc hu ha).trans (abs_tail h hu ha).symm
  · congr 1
    ext ω
    refine iff_of_true ?_ (ha.trans (abs_nonneg _))
    exact ha.trans ((le_maxTo_iff (hc ω)).2 ⟨0, zero_le, (h.zero ω).ge⟩)

/-- `(B_t, max W)` for a motion `W` that is independent of `B_t`. -/
theorem law_pair {X : Ω → ℝ} {W : ℝ≥0 → Ω → ℝ} (hX : Measurable X) (h : IsBrownian W P)
    (hc : ∀ ω, Continuous fun t => W t ω) (hi : IndepFun X (fun ω t => W t ω) P) {u : ℝ≥0}
    (hu : 0 < u) : P.map (fun ω => (X ω, maxTo (fun s => W s ω) u)) =
      (P.map X).prod ((gaussianReal 0 u).map fun y => |y|) := by
  have := h.isProbabilityMeasure
  have m := measurable_maxTo h.measurable hc u
  -- the maximum is measurable for the `σ`-algebra that `W` generates
  have m' : Measurable[MeasurableSpace.comap (fun ω t => W t ω) inferInstance]
      fun ω => maxTo (fun s => W s ω) u :=
    @measurable_maxTo _ (MeasurableSpace.comap (fun ω t => W t ω) inferInstance) W
      (fun s => measurable_iff_comap_le.2 (by
        rintro _ ⟨C, hC, rfl⟩
        exact ⟨_, measurable_pi_apply s hC, rfl⟩)) hc u
  have hi' : IndepFun X (fun ω => maxTo (fun s => W s ω) u) P := (IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 hi) m'.comap_le)
  rw [hi'.map_prod_eq_prod_map_map hX.aemeasurable m.aemeasurable, law_max h hc hu]

theorem step1 (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) {t : ℝ≥0} (h0 : 0 < t)
    (h1 : t < 1) : P {ω | lastZero (fun s => B s ω) ≤ t} =
      plane {z | √(1 - t) * |z.2| < √t * |z.1|} := by
  have := h.isProbabilityMeasure
  have hu : 0 < 1 - t := tsub_pos_of_lt h1
  have hW := Scaling.shift h t
  have cW (ω : Ω) : Continuous fun s => B (t + s) ω - B t ω :=
    ((hc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hi : IndepFun (B t) (fun ω (s : ℝ≥0) => B (t + s) ω - B t ω) P :=
    (indep_fixed h t).comp (measurable_pi_apply (⟨t, mem_Iic.2 le_rfl⟩ : Iic t)) measurable_id
  have hi' : IndepFun (B t) (fun ω (s : ℝ≥0) => -(B (t + s) ω - B t ω)) P :=
    hi.comp measurable_id (measurable_pi_iff.2 fun s => (measurable_pi_apply s).neg :
      Measurable fun (x : ℝ≥0 → ℝ) s => -x s)
  have l1 := law_pair (h.measurable t) hW cW hi hu
  have l2 := law_pair (h.measurable t) (neg hW) (fun ω => (cW ω).neg) hi' hu
  have m1 := (h.measurable t).prodMk (measurable_maxTo hW.measurable cW (1 - t))
  have m2 := (h.measurable t).prodMk
    (measurable_maxTo (neg hW).measurable (fun ω => (cW ω).neg) (1 - t))
  set ν := (P.map (B t)).prod ((gaussianReal 0 (1 - t)).map fun y => |y|)
  -- the two signs of `B_t`
  let C1 : Set (ℝ × ℝ) := {z | z.1 < 0 ∧ z.2 < |z.1|}
  let C2 : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ z.2 < |z.1|}
  have hC1 : MeasurableSet C1 := (measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_lt measurable_snd measurable_fst.norm)
  have hC2 : MeasurableSet C2 := (measurableSet_lt measurable_const measurable_fst :
    MeasurableSet {z : ℝ × ℝ | 0 < z.1}).inter
    (measurableSet_lt measurable_snd measurable_fst.norm)
  have e1 : {ω | lastZero (fun s => B s ω) ≤ t} =ᵐ[P]
      ((fun ω => (B t ω, maxTo (fun s => B (t + s) ω - B t ω) (1 - t))) ⁻¹' C1 ∪
        (fun ω => (B t ω, maxTo (fun s => -(B (t + s) ω - B t ω)) (1 - t))) ⁻¹' C2 : Set Ω) := by
    filter_upwards [null_point h h0 0] with ω hω
    simp only [C1, C2, mem_union, mem_preimage, mem_ofPred_eq]
    rcases lt_or_gt_of_ne hω with h2 | h2
    · rw [no_zero_iff (hc ω) (h.zero ω) h1.le h2, abs_of_neg h2]
      simp [h2, h2.not_gt]
    · have h3 := no_zero_iff (f := fun s => -B s ω) (hc ω).neg (by simp [h.zero]) h1.le (by simpa)
      have h4 : lastZero (fun s => -B s ω) = lastZero fun s => B s ω := by simp [lastZero]
      rw [h4] at h3
      rw [h3, abs_of_pos h2]
      simp only [h2, h2.not_gt, false_and, true_and, false_or, neg_neg]
      rw [show (fun s => -B (t + s) ω - -B t ω) = fun s => -(B (t + s) ω - B t ω) by ext; ring]
  have mν : MeasurableSet {z : ℝ × ℝ | z.2 < |z.1|} :=
    measurableSet_lt measurable_snd measurable_fst.norm
  rw [measure_congr e1, measure_union _ (m2 hC2), ← Measure.map_apply m1 hC1,
    ← Measure.map_apply m2 hC2, l1, l2, ← measure_union _ hC2]
  · -- `B_t` has the distribution of `√t X`, and `W_{1-t}` the one of `√(1-t) Y`
    have e2 : ν = plane.map (Prod.map (fun x => √t * x) fun y => |√((1 - t : ℝ≥0) : ℝ) * y|) := by
      have h3 (v : ℝ≥0) : (gaussianReal 0 1).map (fun x => √v * x) = gaussianReal 0 v := by
        rw [gaussianReal_map_const_mul, mul_zero, mul_one]
        congr 1; ext; simp
      have h5 : (gaussianReal 0 (1 - t)).map (fun y => |y|) =
          (gaussianReal 0 1).map fun y => |√((1 - t : ℝ≥0) : ℝ) * y| := by
        rw [← h3 (1 - t), Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), h3, ← h.law_pos h0, ← h5]
    have e3 : (C1 ∪ C2 : Set (ℝ × ℝ)) =ᵐ[ν] {z : ℝ × ℝ | z.2 < |z.1|} := by
      have h3 : ∀ᵐ z ∂ν, z.1 ≠ 0 := by
        have := nullSingletonClass_gaussianReal (μ := 0) h0.ne'
        have h4 : ∀ᵐ x ∂P.map (B t), x ≠ 0 := by
          rw [h.law_pos h0]
          exact measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ))
        exact Measure.quasiMeasurePreserving_fst.ae h4
      filter_upwards [h3] with z hz
      simp only [C1, C2, mem_union, mem_ofPred_eq, ← or_and_right]
      exact and_iff_right (lt_or_gt_of_ne hz)
    rw [measure_congr e3, e2, Measure.map_apply (by fun_prop) mν]
    congr 1
    ext z
    simp only [mem_preimage, Prod.map, mem_ofPred_eq, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      NNReal.coe_sub h1.le, NNReal.coe_one]
  · exact Set.disjoint_left.2 fun z h2 h3 => h2.1.not_gt h3.1
  · exact Set.disjoint_left.2 fun ω h2 h3 => h2.1.not_gt h3.1

/-! ### The claim, also for `t = 0` and `t = 1` -/

theorem arcsine_continuous (h : IsBrownian B P) (hc : ∀ ω, Continuous fun t => B t ω) {t : ℝ≥0}
    (h1 : t ≤ 1) : P {ω | lastZero (fun s => B s ω) ≤ t} =
      ENNReal.ofReal (2 / Real.pi * Real.arcsin √t) := by
  have := h.isProbabilityMeasure
  have mid {s : ℝ≥0} (h2 : 0 < s) (h3 : s < 1) := (step1 h hc h2 h3).trans
    (arcsine_law (t := s) (by exact_mod_cast h2) (by exact_mod_cast h3))
  rcases eq_or_lt_of_le h1 with rfl | h1
  · have : {ω | lastZero (fun s => B s ω) ≤ 1} = univ :=
      eq_univ_of_forall fun ω => (isGreatest_lastZero (hc ω) (h.zero ω)).1.1
    rw [this, measure_univ]
    have := Real.pi_pos
    rw [NNReal.coe_one, Real.sqrt_one, Real.arcsin_one, ← ENNReal.ofReal_one]
    congr 1; field_simp
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with rfl | h0
  · -- `P(L ≤ 0) ≤ P(L ≤ s) → 0` for `s → 0`
    have h2 : Tendsto (fun s : ℝ≥0 => ENNReal.ofReal (2 / Real.pi * Real.arcsin √s)) (𝓝[>] 0)
        (𝓝 0) := by
      have : Continuous fun s : ℝ≥0 => ENNReal.ofReal (2 / Real.pi * Real.arcsin √s) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_arcsin.comp
          (Real.continuous_sqrt.comp NNReal.continuous_coe)))
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 : P {ω | lastZero (fun s => B s ω) ≤ 0} = 0 := by
      refine le_antisymm (ge_of_tendsto h2 ?_) zero_le
      filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ≥0) < 1)] with s hs
      rw [← mid hs.1 hs.2]
      refine measure_mono fun ω hω => ?_
      have hω : lastZero (fun s => B s ω) ≤ 0 := hω
      exact mem_ofPred_eq ▸ hω.trans zero_le
    rw [h3]; simp
  · exact mid h0 h1

/-- `prob.brownian.arcsine.proof`. -/
theorem arcsine (h : IsBrownian B P) :
    (∀ᵐ ω ∂P, IsGreatest {t : ℝ≥0 | t ≤ 1 ∧ B t ω = 0} (lastZero fun s => B s ω)) ∧
    ∀ t : ℝ≥0, t ≤ 1 → P {ω | lastZero (fun s => B s ω) ≤ t} =
      ENNReal.ofReal (2 / Real.pi * Real.arcsin √t) := by
  -- Change `B` on a set of probability `0` such that all paths are continuous.
  obtain ⟨B', h', hc, e⟩ := exists_continuous h
  refine ⟨?_, fun t ht => (measure_congr ?_).trans (arcsine_continuous h' hc ht)⟩
  · filter_upwards [h.continuous] with ω hω
    exact isGreatest_lastZero hω (h.zero ω)
  · filter_upwards [e] with ω hω
    simp only [hω]

end Arche.Lessons.Brownian.Arcsine

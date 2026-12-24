import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic
import TauCeti.Probability.Process.Kolmogorov.Chentsov
import TauCeti.MeasureTheory.Measure.ContinuousMap
import TauCeti.Probability.BrownianMotion.ProjectiveLimit

/-! Brownian paths as random elements of `C(ℝ≥0, ℝ)`: the results that the atoms of
`prob-donsker` cite from `prob-brownian`. Existence, uniqueness of the law, the scaling,
and the Markov property at a random time that depends only on the path up to that time. -/

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
noncomputable section
namespace Arche.Lessons.ProbDonsker.Shared

/-- The continuous functions on `[0,∞)`. -/
abbrev Traj := C(ℝ≥0, ℝ)

/-- The path after the time `t`, moved to start at `0`. -/
def shift (t : ℝ≥0) (w : Traj) : Traj := ⟨fun s => w (t + s) - w t, by fun_prop⟩

/-- The path that stands still from the time `t` on. -/
def stop (t : ℝ≥0) (w : Traj) : Traj := ⟨fun s => w (min s t), by fun_prop⟩

@[simp] lemma shift_apply (t : ℝ≥0) (w : Traj) (s : ℝ≥0) : shift t w s = w (t + s) - w t := rfl
@[simp] lemma stop_apply (t : ℝ≥0) (w : Traj) (s : ℝ≥0) : stop t w s = w (min s t) := rfl

lemma measurable_shift : Measurable (fun p : ℝ≥0 × Traj => shift p.1 p.2) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro s
  have : Continuous (fun p : ℝ≥0 × Traj => p.2 (p.1 + s) - p.2 p.1) := by fun_prop
  exact this.measurable

lemma continuous_shift (w : Traj) : Continuous (fun t => shift t w) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have : Continuous (fun p : ℝ≥0 × ℝ≥0 => w (p.1 + p.2) - w p.1) := by fun_prop
  exact this

lemma measurable_shift_const (t : ℝ≥0) : Measurable (shift t) :=
  measurable_shift.comp (measurable_const.prodMk measurable_id)

lemma measurable_stop (t : ℝ≥0) : Measurable (stop t) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro s
  exact ContinuousMap.measurable_eval _

/-- The fourth moment of a normal variable is a multiple of the square of the variance. -/
lemma fourth_moment (v : ℝ≥0) : ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(gaussianReal 0 v)
    = (v : ℝ≥0∞) ^ (2 : ℝ) * ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(gaussianReal 0 1) := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√v)
  have e : NNReal.mk ((√(v:ℝ)) ^ 2) (sq_nonneg _) * 1 = v := by
    ext; simp
  rw [mul_zero, e] at h
  rw [← h, lintegral_map (by fun_prop) (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun x => ?_
  rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 1
  have : ‖√(v:ℝ)‖ₑ ^ 2 = (v : ℝ≥0∞) := by
    rw [← eNorm_pow, Real.sq_sqrt v.coe_nonneg, Real.eNorm_eq_ofReal v.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [← this, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `prob.brownian.construction`: there is a Brownian motion with continuous paths. -/
lemma exists_wiener : ∃ W : Measure Traj, IsBrownianReal (fun t w => w t) W := by
  let Q := TauCeti.Probability.brownianProjectiveLimit
  have hB : IsPreBrownianReal (fun t (ω : ℝ≥0 → ℝ) => ω t) Q :=
    TauCeti.Probability.isPreBrownianReal_eval_brownianProjectiveLimit
  set K := ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(gaussianReal 0 1) with hK
  have hfin : K ≠ ∞ := by
    have := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      (by fun_prop)] at this
    simpa [hK] using this.ne
  have hk : IsKolmogorovProcess (fun t (ω : ℝ≥0 → ℝ) => ω t) Q 4 2 K.toNNReal := by
    refine IsKolmogorovProcess.mk_of_secondCountableTopology (fun s => by fun_prop)
      (fun s t => ?_) (by norm_num) (by norm_num)
    have h := (hB.hasLaw_sub s t).lintegral_comp (f := fun x => ‖x‖ₑ ^ (4:ℝ)) (by fun_prop)
    simp only [Pi.sub_apply, ← eDist_eq_eNorm_sub] at h
    rw [h, fourth_moment, ENNReal.coe_toNNReal hfin, mul_comm]
    refine le_of_eq ?_
    congr 2
  obtain ⟨Y, h1, h2, h3, -⟩ := hk.exists_continuous_modification (by norm_num)
  have hY : IsPreBrownianReal Y Q := hB.congr fun t => (h3 t).symm
  let F : (ℝ≥0 → ℝ) → Traj := fun ω => ⟨fun t => Y t ω, h2 ω⟩
  have hF : Measurable F := ContinuousMap.measurable_iff_eval.2 h1
  refine ⟨Q.map F, ⟨⟨fun I => ⟨(ContinuousMap.measurable_finsetRestrict I).aemeasurable, ?_⟩⟩,
    ae_of_all _ fun w => w.continuous⟩⟩
  rw [Measure.map_map (ContinuousMap.measurable_finsetRestrict I) hF]
  exact (hY.hasLaw I).map_eq

/-- The law of a Brownian motion with continuous paths. -/
def wiener : Measure Traj := exists_wiener.choose

lemma brownian_wiener : IsBrownianReal (fun t (w : Traj) => w t) wiener :=
  exists_wiener.choose_spec

instance : IsProbabilityMeasure wiener :=
  brownian_wiener.isGaussianProcess.isProbabilityMeasure

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- All Brownian motions with continuous paths have the same law. -/
lemma law_eq {X : Ω → Traj} (h : IsPreBrownianReal (fun t ω => X ω t) P) :
    HasLaw X wiener P := by
  have hm : AEMeasurable X P := ContinuousMap.aemeasurable_iff_eval.2 h.aemeasurable
  refine ⟨hm, ?_⟩
  refine TauCeti.continuousMap_measure_ext_of_forall_finset_map_restrict_eq fun I => ?_
  rw [AEMeasurable.map_map_of_aemeasurable
    (ContinuousMap.measurable_finsetRestrict I).aemeasurable hm]
  exact (h.hasLaw I).map_eq.trans (brownian_wiener.hasLaw I).map_eq.symm

lemma ae_zero : ∀ᵐ w ∂wiener, w 0 = 0 := brownian_wiener.eval_zero_ae_eq_zero

/-- `prob.brownian.scaling` (b). -/
def scale (c : ℝ≥0) (w : Traj) : Traj := ⟨fun t => (√c)⁻¹ * w (c * t), by fun_prop⟩

lemma measurable_scale (c : ℝ≥0) : Measurable (scale c) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro s
  exact (ContinuousMap.measurable_eval _).const_mul _

lemma map_scale {c : ℝ≥0} (hc : c ≠ 0) : wiener.map (scale c) = wiener :=
  (law_eq (P := wiener) (X := scale c) (brownian_wiener.smul hc).toIsPreBrownianReal).map_eq

lemma map_shift (t : ℝ≥0) : wiener.map (shift t) = wiener :=
  (law_eq (P := wiener) (X := shift t) (brownian_wiener.shift t).toIsPreBrownianReal).map_eq

/-- What happens up to the time `t` is independent of the path after `t`. -/
lemma weak_markov (t : ℝ≥0) {D S : Set Traj} (hD : MeasurableSet D) (hS : MeasurableSet S)
    (h : ∀ w w', (∀ s ≤ t, w s = w' s) → w ∈ D → w' ∈ D) :
    wiener (D ∩ shift t ⁻¹' S) = wiener D * wiener S := by
  have hi := (brownian_wiener.indepFun_shift t).symm
  have h1 : MeasurableSpace.comap (stop t) inferInstance
      ≤ MeasurableSpace.comap (fun (w : Traj) (s : Iic t) => w s) inferInstance := by
    rw [← measurable_iff_comap_le,
      @ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (MeasurableSpace.comap _ _)]
    intro s
    have : (fun w : Traj => stop t w s) = (fun x : Iic t → ℝ => x ⟨min s t, mem_Iic.2 (min_le_right s t)⟩) ∘
      (fun (w : Traj) (s : Iic t) => w s) := rfl
    rw [this]
    exact (measurable_pi_apply _).comp (comap_measurable _)
  have h2 : MeasurableSpace.comap (shift t) inferInstance
      ≤ MeasurableSpace.comap (fun (w : Traj) (s : ℝ≥0) => w (t + s) - w t) inferInstance := by
    rw [← measurable_iff_comap_le,
      @ContinuousMap.measurable_iff_eval _ _ _ _ _ _ _ _ _ _ _ (MeasurableSpace.comap _ _)]
    intro s
    exact (measurable_pi_apply s).comp
      (comap_measurable (fun (w : Traj) (s : ℝ≥0) => w (t + s) - w t))
  have h3 := indep_of_indep_of_le_right (indep_of_indep_of_le_left hi h1) h2
  have hD' : stop t ⁻¹' D = D := by
    ext w
    exact ⟨h (stop t w) w fun s hs => by simp [hs], h w (stop t w) fun s hs => by simp [hs]⟩
  have := Indep_iff _ _ _ |>.1 h3 _ _ ⟨D, hD, hD'⟩ ⟨S, hS, rfl⟩
  rw [this, ← Measure.map_apply (measurable_shift_const t) hS, map_shift]

/-- `f` is determined by the path up to the time `T`. -/
def Known {E : Type*} (T : Traj → ℝ≥0∞) (f : Traj → E) : Prop :=
  ∀ (t : ℝ≥0) (w w' : Traj), T w < t → (∀ s ≤ t, w s = w' s) → f w' = f w

variable {E : Type*} [MeasurableSpace E]

/-- The Markov property at the times `⌊nT⌋/n + 1/n`. -/
lemma markov_grid {T : Traj → ℝ≥0∞} (hT : Measurable T) (hT' : Known T T)
    (hf : ∀ᵐ w ∂wiener, T w < ∞) {Z : Traj → E} (hZ : Measurable Z) (hZ' : Known T Z)
    {A : Set E} (hA : MeasurableSet A) {S : Set Traj} (hS : MeasurableSet S) (n : ℕ) :
    wiener (Z ⁻¹' A ∩ {w | shift ((⌊(n + 1 : ℝ≥0) * (T w).toNNReal⌋₊ + 1 : ℝ≥0) / (n + 1)) w ∈ S})
      = wiener (Z ⁻¹' A) * wiener S := by
  let N : Traj → ℕ := fun w => ⌊(n + 1 : ℝ≥0) * (T w).toNNReal⌋₊
  have hN : Measurable N := Nat.measurable_floor.comp (hT.ennreal_toNNReal.const_mul _)
  let D : ℕ → Set Traj := fun j => Z ⁻¹' A ∩ {w | T w < ∞} ∩ N ⁻¹' {j}
  have hDm : ∀ j, MeasurableSet (D j) := fun j =>
    ((hZ hA).inter (measurableSet_lt hT measurable_const)).inter (hN (measurableSet_singleton j))
  have hdis : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    refine Set.disjoint_left.2 fun w h1 h2 => hij ?_
    exact h1.2.symm.trans h2.2
  have key : ∀ j : ℕ, wiener (D j ∩ shift ((j + 1 : ℝ≥0) / (n + 1)) ⁻¹' S)
      = wiener (D j) * wiener S := by
    intro j
    refine weak_markov _ (hDm j) hS fun w w' hw ⟨⟨h1, h2⟩, h3⟩ => ?_
    have hlt : T w < ((j + 1 : ℝ≥0) / (n + 1) : ℝ≥0) := by
      have h2' : T w ≠ ∞ := h2.ne
      rw [← ENNReal.coe_toNNReal h2', ENNReal.coe_lt_coe, lt_div_iff₀ (by positivity), mul_comm]
      have := Nat.lt_floor_add_one ((n + 1 : ℝ≥0) * (T w).toNNReal)
      have h3' : ⌊(n + 1 : ℝ≥0) * (T w).toNNReal⌋₊ = j := h3
      rwa [h3'] at this
    have e1 := hT' _ w w' hlt hw
    have e2 := hZ' _ w w' hlt hw
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa [e2] using h1
    · simpa [e1] using h2
    · simpa [N, e1] using h3
  have hU : ⋃ j, D j = Z ⁻¹' A ∩ {w | T w < ∞} := by
    ext w; simp [D]
  have hUm : wiener (Z ⁻¹' A) = ∑' j, wiener (D j) := by
    rw [← measure_iUnion hdis hDm, hU]
    refine measure_congr ?_
    filter_upwards [hf] with w hw
    exact ⟨fun h => ⟨h, hw⟩, fun h => h.1⟩
  rw [hUm, ← ENNReal.tsum_mul_right]
  simp_rw [← key]
  have hSj : ∀ j : ℕ, MeasurableSet (D j ∩ shift ((j + 1 : ℝ≥0) / (n + 1)) ⁻¹' S) := fun j =>
    (hDm j).inter (measurable_shift_const _ hS)
  rw [← measure_iUnion (fun i j hij => (hdis hij).mono inter_subset_left inter_subset_left) hSj]
  refine measure_congr ?_
  filter_upwards [hf] with w hw
  refine ⟨fun h => mem_iUnion.2 ⟨N w, ⟨⟨h.1, hw⟩, rfl⟩, h.2⟩, fun h => ?_⟩
  obtain ⟨j, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := mem_iUnion.1 h
  refine ⟨h1, ?_⟩
  have h3' : ⌊(n + 1 : ℝ≥0) * (T w).toNNReal⌋₊ = j := h3
  simpa [h3'] using h4

/-- `prob.brownian.markov` (a): if `T` is finite almost surely and determined by the path up to
`T`, then the path after `T` is a Brownian motion independent of all that is determined by the
path up to `T`. -/
theorem strong_markov {T : Traj → ℝ≥0∞} (hT : Measurable T) (hT' : Known T T)
    (hf : ∀ᵐ w ∂wiener, T w < ∞) {Z : Traj → E} (hZ : Measurable Z) (hZ' : Known T Z) :
    wiener.map (fun w => (Z w, shift (T w).toNNReal w)) = (wiener.map Z).prod wiener := by
  have hs : Measurable (fun w => shift (T w).toNNReal w) :=
    measurable_shift.comp (hT.ennreal_toNNReal.prodMk measurable_id)
  symm
  refine Measure.prod_eq fun A S hA hS => ?_
  rw [Measure.map_apply (hZ.prodMk hs) (hA.prod hS), Measure.map_apply hZ hA]
  let r : ℕ → Traj → ℝ≥0 := fun n w => (⌊(n + 1 : ℝ≥0) * (T w).toNNReal⌋₊ + 1 : ℝ≥0) / (n + 1)
  have hr : ∀ n, Measurable (r n) := fun n =>
    (((measurable_from_top (f := fun j : ℕ => (j : ℝ≥0))).comp
      (Nat.measurable_floor.comp (hT.ennreal_toNNReal.const_mul _))).add_const _).div_const _
  have hrs : ∀ n, Measurable (fun w => shift (r n w) w) := fun n =>
    measurable_shift.comp ((hr n).prodMk measurable_id)
  have hlim : ∀ w, Tendsto (fun n => r n w) atTop (𝓝 (T w).toNNReal) := by
    intro w
    set x := (T w).toNNReal
    have h1 : Tendsto (fun n : ℕ => x + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (x + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => ?_)
      fun n => ?_
    · change x ≤ (⌊(n + 1 : ℝ≥0) * x⌋₊ + 1 : ℝ≥0) / (n + 1)
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (Nat.lt_floor_add_one _).le
    · change (⌊(n + 1 : ℝ≥0) * x⌋₊ + 1 : ℝ≥0) / (n + 1) ≤ x + 1 / (n + 1)
      rw [div_le_iff₀ (by positivity), add_mul x,
        one_div_mul_cancel (by positivity : (n + 1 : ℝ≥0) ≠ 0), mul_comm x]
      gcongr
      exact Nat.floor_le (by positivity)
  have e : (wiener.restrict (Z ⁻¹' A)).map (fun w => shift (T w).toNNReal w)
      = wiener (Z ⁻¹' A) • wiener := by
    have hfin : IsFiniteMeasure (wiener (Z ⁻¹' A) • wiener) :=
      Measure.smul_finite _ (measure_ne_top _ _)
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
    have hn : ∀ n, ∫ w, g (shift (r n w) w) ∂(wiener.restrict (Z ⁻¹' A))
        = ∫ w, g w ∂(wiener (Z ⁻¹' A) • wiener) := by
      intro n
      rw [← integral_map (φ := fun w => shift (r n w) w) (hrs n).aemeasurable
        g.continuous.measurable.aestronglyMeasurable]
      congr 1
      ext S hS
      rw [Measure.map_apply (hrs n) hS, Measure.restrict_apply (hrs n hS), inter_comm,
        smul_apply, smul_eq_mul]
      exact markov_grid hT hT' hf hZ hZ' hA hS n
    rw [integral_map hs.aemeasurable g.continuous.measurable.aestronglyMeasurable]
    refine tendsto_nhds_unique (?_ : Tendsto
      (fun n => ∫ w, g (shift (r n w) w) ∂(wiener.restrict (Z ⁻¹' A))) atTop _) ?_
    · refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
        (fun n => (g.continuous.measurable.comp (hrs n)).aestronglyMeasurable)
        (integrable_const _) (fun n => ae_of_all _ fun w => g.norm_coe_le_norm _)
        (ae_of_all _ fun w => ?_)
      exact ((g.continuous.comp (continuous_shift w)).tendsto _).comp (hlim w)
    · simp_rw [hn]; exact tendsto_const_nhds
  have := congrArg (fun m => m S) e
  simp only [Measure.map_apply hs hS, Measure.restrict_apply (hs hS), smul_apply,
    smul_eq_mul] at this
  rw [← this, inter_comm]
  rfl

end Arche.Lessons.ProbDonsker.Shared

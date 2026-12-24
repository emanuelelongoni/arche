import Arche.Lessons.ProbDonsker.Donsker
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The highest point of a long random walk, `prob.donsker.maximum`. The reflection principle,
which the proof cites, is derived here from the Markov property. -/

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped NNReal ENNReal
noncomputable section
namespace Arche.Lessons.ProbDonsker.Maximum
open Shared Exit Donsker

/-- `Φ(w) = max_t w(t)`. -/
def top (w : C(I, ℝ)) : ℝ := ⨆ t, w t

lemma bdd (w : C(I, ℝ)) : BddAbove (range w) := (isCompact_range w.continuous).bddAbove

/-- The supremum is a maximum. -/
lemma top_attained (w : C(I, ℝ)) : ∃ t, top w = w t := by
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty w.continuous.continuousOn
  exact ⟨t, le_antisymm (ciSup_le fun s => ht (mem_univ s)) (le_ciSup (bdd w) t)⟩

lemma le_top (w : C(I, ℝ)) (t : I) : w t ≤ top w := le_ciSup (bdd w) t

/-- Step 1: `|Φ(w) - Φ(w')| ≤ ‖w - w'‖`, so `Φ` is continuous. -/
lemma top_lipschitz (w w' : C(I, ℝ)) : |top w - top w'| ≤ dist w w' := by
  have key : ∀ v v' : C(I, ℝ), top v - top v' ≤ dist v v' := by
    intro v v'
    obtain ⟨t, ht⟩ := top_attained v
    have h1 := ContinuousMap.dist_apply_le_dist (f := v) (g := v') t
    rw [Real.dist_eq] at h1
    linarith [le_abs_self (v t - v' t), le_top v' t]
  rw [abs_le]
  constructor
  · have := key w' w
    rw [dist_comm] at this
    linarith
  · exact key w w'

lemma continuous_top : Continuous top := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun w w' => ?_).continuous
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact top_lipschitz w w'

/-- Step 1: the maximum of `W_n` is attained at one of the points `k/n`. -/
lemma top_polygon {n : ℕ} (hn : 0 < n) (s : ℕ → ℝ) :
    top (polygon n s) = (√n)⁻¹ * (Finset.range (n + 1)).sup' ⟨0, by simp⟩ s := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (0 : ℝ) ≤ (√n)⁻¹ := by positivity
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun t => ?_
    obtain ⟨k, hk, k1, k2⟩ := exists_piece hn t
    set M := (Finset.range (n + 1)).sup' ⟨0, by simp⟩ s
    have m1 : (√n)⁻¹ * s k ≤ (√n)⁻¹ * M := mul_le_mul_of_nonneg_left
      (Finset.le_sup' s (Finset.mem_range.2 (by omega))) hq
    have m2 : (√n)⁻¹ * s (k + 1) ≤ (√n)⁻¹ * M := mul_le_mul_of_nonneg_left
      (Finset.le_sup' s (Finset.mem_range.2 (by omega))) hq
    rw [polygon_linear s hk k1 k2]
    nlinarith
  · obtain ⟨k, hk, e⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (n + 1)) ⟨0, by simp⟩ s
    have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have ht : (k : ℝ) / n ∈ I :=
      ⟨by positivity, (div_le_one hn').2 (by exact_mod_cast hk')⟩
    rw [e, ← polygon_node s hn hk' (t := ⟨k / n, ht⟩) rfl]
    exact le_top _ _

/-! `prob.brownian.reflection`: `P(M ≥ a) = P(|B_1| ≥ a)`. -/

/-- When the path reaches `[a,∞)`, its value is `a`. -/
lemma at_level {a : ℝ} (ha : 0 < a) {w : Traj} (h0 : w 0 = 0) (h : hit (Ici a) w < ∞) :
    w (hit (Ici a) w).toNNReal = a := by
  refine le_antisymm ?_ (hit_mem isClosed_Ici h)
  set t := (hit (Ici a) w).toNNReal with ht
  have e : (t : ℝ≥0∞) = hit (Ici a) w := ENNReal.coe_toNNReal h.ne
  have hne : 0 < t := by
    rw [pos_iff_ne_zero]
    intro h1
    have := hit_mem isClosed_Ici h
    rw [← ht, h1, h0] at this
    exact absurd this (not_le.2 ha)
  have hs : Iio t ⊆ w ⁻¹' Iic a := by
    intro s hs
    by_contra hc
    have h2 : hit (Ici a) w ≤ s := hit_le (show a ≤ w s from (not_le.1 hc).le)
    rw [← e, ENNReal.coe_le_coe] at h2
    exact absurd h2 (not_le.2 hs)
  have := (isClosed_Iic.preimage w.continuous).closure_subset_iff.2 hs
  rw [closure_Iio' (a := t) ⟨0, hne⟩] at this
  exact this self_mem_Iic

lemma half (v : ℝ≥0) (hv : v ≠ 0) : gaussianReal 0 v (Ioi 0) = 1 / 2 := by
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have h1 : gaussianReal 0 v (Iio 0) = gaussianReal 0 v (Ioi 0) := by
    conv_lhs => rw [← neg_zero (G := ℝ), ← gaussianReal_map_neg, neg_zero]
    rw [Measure.map_apply measurable_neg measurableSet_Iio]
    congr 1; ext x; simp
  have h2 := prob_add_prob_compl (μ := gaussianReal 0 v) (measurableSet_Ioi (a := (0:ℝ)))
  rw [compl_Ioi, ← Iio_union_right, measure_union (by simp) (measurableSet_singleton _),
    measure_singleton, add_zero, h1, ← two_mul] at h2
  rw [ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top, h2]

/-- Start afresh at the first visit to `a`; the path is then above `a` at the time `1` with
probability `1/2`. -/
lemma reflection {a : ℝ} (ha : 0 < a) :
    wiener {w | a ≤ top (restr w)} = 2 * wiener {w : Traj | a < w 1} := by
  have hK : IsClosed (Ici a) := isClosed_Ici
  let T : Traj → ℝ≥0∞ := fun w => min (hit (Ici a) w) ((1 : ℝ≥0) : ℝ≥0∞)
  have hT : Measurable T := (measurable_hit hK).min measurable_const
  have hT' : Known T T := known_min (known_hit hK) 1
  have hTf : ∀ w, T w < ∞ := fun w => (min_le_right _ _).trans_lt ENNReal.coe_lt_top
  have hZ' : Known T (fun w => (T w).toNNReal) := fun t w w' h1 h2 => by
    simp only [hT' t w w' h1 h2]
  have hM := strong_markov hT hT' (ae_of_all _ hTf) hT.ennreal_toNNReal hZ'
  have hpm : Measurable (fun w => ((T w).toNNReal, shift (T w).toNNReal w)) :=
    hT.ennreal_toNNReal.prodMk (measurable_shift.comp (hT.ennreal_toNNReal.prodMk measurable_id))
  let S : Set (ℝ≥0 × Traj) := {p | p.1 < 1} ∩ {p | 0 < p.2 (1 - p.1)}
  have hg : Measurable (fun p : ℝ≥0 × Traj => p.2 (1 - p.1)) :=
    measurable_eval.comp (f := fun p : ℝ≥0 × Traj => (1 - p.1, p.2))
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hS : MeasurableSet S := (measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const hg)
  have hT1 : ∀ w, (T w).toNNReal < 1 ↔ hit (Ici a) w < 1 := by
    intro w
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal (hTf w).ne, ENNReal.coe_one]
    simp [T]
  -- `w 1 > a` means: the level is reached before `1`, and the path rises after that
  have e1 : {w : Traj | a < w 1} =ᵐ[wiener]
      (fun w => ((T w).toNNReal, shift (T w).toNNReal w)) ⁻¹' S := by
    filter_upwards [ae_zero] with w h0
    have hiff : a < w 1 ↔ (T w).toNNReal < 1 ∧ 0 < shift (T w).toNNReal w (1 - (T w).toNNReal) := by
      have hval : hit (Ici a) w < 1 → shift (T w).toNNReal w (1 - (T w).toNNReal) = w 1 - a := by
        intro h
        have e : T w = hit (Ici a) w := min_eq_left (by simpa using h.le)
        rw [shift_apply, add_tsub_cancel_of_le ((hT1 w).2 h).le, e,
          at_level ha h0 (h.trans ENNReal.one_lt_top)]
      constructor
      · intro h
        have h1 : hit (Ici a) w ≤ 1 := by simpa using hit_le (K := Ici a) (w := w) (t := 1) h.le
        have h2 : hit (Ici a) w < 1 := by
          refine h1.lt_of_ne fun h3 => ?_
          have := at_level ha h0 (h1.trans_lt ENNReal.one_lt_top)
          rw [h3, ENNReal.toNNReal_one] at this
          exact h.ne' this
        exact ⟨(hT1 w).2 h2, by rw [hval h2]; linarith⟩
      · rintro ⟨h1, h2⟩
        rw [hval ((hT1 w).1 h1)] at h2
        linarith
    exact hiff
  have e2 : wiener {w : Traj | a < w 1} = wiener {w | hit (Ici a) w < 1} * (1 / 2) := by
    rw [measure_congr e1, ← Measure.map_apply hpm hS, hM, Measure.prod_apply hS]
    have : ∀ z : ℝ≥0, wiener (Prod.mk z ⁻¹' S) = (Iio 1).indicator (fun _ => 1 / 2) z := by
      intro z
      by_cases hz : z < 1
      · rw [indicator_of_mem (mem_Iio.2 hz)]
        have h1 := (brownian_wiener.hasLaw_eval (1 - z)).measure_eq (p := fun x => 0 < x)
          measurableSet_Ioi
        rw [show Prod.mk z ⁻¹' S = {w : Traj | 0 < w (1 - z)} by ext w; simp [S, hz], h1]
        exact half _ (tsub_pos_of_lt hz).ne'
      · rw [indicator_of_notMem (by simpa using hz),
          show Prod.mk z ⁻¹' S = ∅ by ext w; simp [S, hz], measure_empty]
    simp_rw [this]
    rw [lintegral_indicator_const measurableSet_Iio, mul_comm,
      Measure.map_apply hT.ennreal_toNNReal measurableSet_Iio]
    congr 2
    ext w
    exact hT1 w
  -- `{M ≥ a} = {τ ≤ 1}`, and `τ = 1` has probability `0`
  have e3 : {w | a ≤ top (restr w)} = {w : Traj | hit (Ici a) w ≤ 1} := by
    ext w
    constructor
    · intro h
      obtain ⟨t, ht⟩ := top_attained (restr w)
      have h1 : a ≤ w (t : ℝ).toNNReal := by
        have h2 : a ≤ top (restr w) := h
        rw [ht] at h2; exact h2
      refine (hit_le (K := Ici a) h1).trans ?_
      rw [← ENNReal.coe_one, ENNReal.coe_le_coe]
      exact Real.toNNReal_le_one.2 t.2.2
    · intro h
      have h0 : hit (Ici a) w < ∞ := lt_of_le_of_lt h ENNReal.one_lt_top
      have h1 : a ≤ w (hit (Ici a) w).toNNReal := hit_mem hK h0
      have h2 : (hit (Ici a) w).toNNReal ≤ 1 := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal h0.ne]; exact h
      refine h1.trans ?_
      have := le_top (restr w) ⟨(hit (Ici a) w).toNNReal, NNReal.coe_nonneg _, h2⟩
      simpa [restr] using this
  have e4 : {w : Traj | hit (Ici a) w ≤ 1} =ᵐ[wiener] {w : Traj | hit (Ici a) w < 1} := by
    have hnull : ∀ᵐ w ∂wiener, w 1 ≠ a := by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      have h1 := (brownian_wiener.hasLaw_eval 1).measure_eq (p := fun x => x = a)
        (measurableSet_singleton a)
      refine measure_mono_null (fun w hw => ?_) (h1.trans (measure_singleton a))
      simpa using hw
    filter_upwards [hnull, ae_zero] with w h1 h0
    have hiff : hit (Ici a) w ≤ 1 ↔ hit (Ici a) w < 1 := by
      refine ⟨fun h => h.lt_of_ne fun h3 => h1 ?_, le_of_lt⟩
      have := at_level ha h0 (h.trans_lt ENNReal.one_lt_top)
      rwa [h3, ENNReal.toNNReal_one] at this
    exact hiff
  rw [e3, measure_congr e4, e2, mul_comm (2 : ℝ≥0∞), mul_assoc, one_div,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

lemma measurable_absR : Measurable (fun x : ℝ => |x|) := measurable_norm

/-- Step 2: `M` has the distribution of `|B_1|`. -/
lemma law_top : wiener.map (fun w => top (restr w)) = (gaussianReal 0 1).map (fun x => |x|) := by
  have hm : Measurable fun w : Traj => top (restr w) :=
    continuous_top.measurable.comp measurable_restr
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [Measure.map_apply hm measurableSet_Ici, Measure.map_apply measurable_absR measurableSet_Ici]
  rcases le_or_gt a 0 with ha | ha
  · have h2 : (fun x : ℝ => |x|) ⁻¹' Ici a = univ :=
      eq_univ_of_forall fun x => ha.trans (abs_nonneg x)
    rw [h2, measure_univ]
    refine (prob_compl_eq_zero_iff (hm measurableSet_Ici)).1 ?_
    refine measure_mono_null (fun w hw => ?_) (ae_iff.1 ae_zero)
    intro h0
    refine hw (ha.trans ?_)
    have := le_top (restr w) 0
    simpa [restr, h0] using this
  · have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have h1 := (brownian_wiener.hasLaw_eval 1).measure_eq (p := fun x => a < x) measurableSet_Ioi
    have h2 : (fun x : ℝ => |x|) ⁻¹' Ici a = Iic (-a) ∪ Ici a := by
      ext x; simp [le_abs, le_neg, or_comm]
    have h3 : gaussianReal 0 1 (Iic (-a)) = gaussianReal 0 1 (Ici a) := by
      conv_lhs => rw [← neg_zero (G := ℝ), ← gaussianReal_map_neg]
      rw [Measure.map_apply measurable_neg measurableSet_Iic]
      congr 1; ext x; simp
    rw [h2, measure_union (by
      refine Set.disjoint_left.2 fun x h4 h5 => ?_
      have h4' : x ≤ -a := h4
      have h5' : a ≤ x := h5
      linarith) measurableSet_Ici, h3, ← two_mul]
    refine (reflection ha).trans ?_
    rw [h1]
    exact congrArg (2 * ·) (measure_congr Ioi_ae_eq_Ici)

/-- Step 2: the distribution function of `|B_1|`. -/
lemma cdf_abs {x : ℝ} (hx : 0 ≤ x) : (gaussianReal 0 1).map (fun x => |x|) (Iic x)
    = ENNReal.ofReal (√(2 / Real.pi) * ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2 / 2)) := by
  rw [Measure.map_apply measurable_absR measurableSet_Iic,
    show (fun x : ℝ => |x|) ⁻¹' Iic x = Icc (-x) x by ext y; simp [abs_le],
    gaussianReal_apply_eq_integral 0 one_ne_zero]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have e : ∀ s : ℝ, gaussianPDFReal 0 1 s = (√(2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2) := by
    intro s; simp [gaussianPDFReal]
  simp_rw [e]
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ => Real.exp (-s ^ 2 / 2)) volume a b :=
    fun a b => (by fun_prop : Continuous fun s : ℝ => Real.exp (-s ^ 2 / 2)).intervalIntegrable a b
  rw [intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-x) 0) (hi 0 x)]
  have h1 : ∫ s in (-x)..0, Real.exp (-s ^ 2 / 2) = ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2 / 2) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := x)
      (fun s : ℝ => Real.exp (-s ^ 2 / 2))
    simpa using this.symm
  rw [h1, ← two_mul, ← mul_assoc]
  congr 1
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_div zero_le_two]
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  have h3 : (0 : ℝ) < √2 := by positivity
  have h4 : (0 : ℝ) < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- `prob.donsker.maximum.proof`: the limit distribution of the maximum of a random walk. -/
theorem maximum (hX : ∀ i, AEMeasurable (X i) P) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (h0 : ∫ ω, X 0 ω ∂P = 0)
    (h2 : ∫ ω, X 0 ω ^ 2 ∂P = 1) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => P.real {ω | (Finset.range (n + 1)).sup' ⟨0, by simp⟩
      (fun k => ∑ i ∈ Finset.range k, X i ω) ≤ x * √n}) atTop
      (𝓝 (√(2 / Real.pi) * ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2 / 2))) := by
  have hdis := donsker_distribution hX hi hd h0 h2 brownian_wiener
    (fun w => w.continuous) continuous_top.measurable (ae_of_all _ fun _ => continuous_top.continuousAt)
  have hfr : (wiener.map fun w => top (restr w)) (frontier (Iic x)) = 0 := by
    have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    rw [law_top, frontier_Iic, Measure.map_apply measurable_absR (measurableSet_singleton x)]
    refine measure_mono_null (t := {x} ∪ {-x}) (fun y hy => ?_)
      (measure_union_null (measure_singleton _) (measure_singleton _))
    exact (eq_or_eq_neg_of_abs_eq hy).imp id id
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hdis.tendsto
    (E := Iic x) hfr
  have hlim' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim
  have hval : ((wiener.map fun w => top (restr w)) (Iic x)).toReal
      = √(2 / Real.pi) * ∫ s in (0 : ℝ)..x, Real.exp (-s ^ 2 / 2) := by
    rw [law_top, cdf_abs hx, ENNReal.toReal_ofReal]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (intervalIntegral.integral_nonneg hx fun _ _ => (Real.exp_pos _).le)
  rw [← hval]
  refine hlim'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hq : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  change (P.map (fun ω => top (rescaled n fun i => X i ω)) (Iic x)).toReal = _
  have hm : AEMeasurable (fun ω => top (rescaled n fun i => X i ω)) P :=
    (continuous_top.measurable.comp (measurable_rescaled n)).comp_aemeasurable
      (aemeasurable_pi_iff.2 hX)
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Iic]
  refine congrArg (fun S => (P S).toReal) ?_
  ext ω
  change top (polygon n _) ≤ x ↔ _
  rw [top_polygon hn, inv_mul_le_iff₀ hq, mul_comm]
  rfl

end Arche.Lessons.ProbDonsker.Maximum

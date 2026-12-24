import Arche.Lessons.ProbDonsker.Donsker
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-! Not every bounded Borel function of paths passes to the limit: the length of the path,
`prob.donsker.false-all-functionals.witness`. -/

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped NNReal ENNReal
noncomputable section
namespace Arche.Lessons.ProbDonsker.Functionals
open Shared Donsker

/-- The point `j / 2^m` of `[0,1]`. -/
def dy (m j : ℕ) : I := projIcc 0 1 zero_le_one ((j : ℝ) / 2 ^ m)

lemma dy_zero (m : ℕ) : dy m 0 = 0 := by simp [dy]
lemma dy_top (m : ℕ) : dy m (2 ^ m) = 1 := by simp [dy]
lemma dy_mono (m : ℕ) {i j : ℕ} (h : i ≤ j) : dy m i ≤ dy m j :=
  monotone_projIcc _ (by gcongr)

/-- The sum of the distances of the values at the points `j / 2^m`. -/
def vsum (m : ℕ) (w : C(I, ℝ)) : ℝ := ∑ j ∈ Finset.range (2 ^ m), |w (dy m (j + 1)) - w (dy m j)|

/-- `L(w)`, with values in `[0,∞]`. -/
def len (w : C(I, ℝ)) : ℝ≥0∞ := ⨆ m, ENNReal.ofReal (vsum m w)

/-- `F(w) = 1` if `L(w) < ∞`, and `F(w) = 0` otherwise. -/
def FF (w : C(I, ℝ)) : ℝ := {w | len w < ∞}.indicator 1 w

lemma measurable_len : Measurable len := by
  refine Measurable.iSup fun m => ENNReal.measurable_ofReal.comp ?_
  have : Continuous (vsum m) := by unfold vsum; fun_prop
  exact this.measurable

lemma measurable_FF : Measurable FF :=
  measurable_one.indicator (measurableSet_lt measurable_len measurable_const)

lemma FF_one {w : C(I, ℝ)} (h : len w < ∞) : FF w = 1 := indicator_of_mem (s := {w | len w < ∞}) h _
lemma FF_zero {w : C(I, ℝ)} (h : len w = ∞) : FF w = 0 :=
  indicator_of_notMem (s := {w | len w < ∞}) (by simp [h]) _

lemma FF_bound (w : C(I, ℝ)) : |FF w| ≤ 1 := by
  rcases eq_or_ne (len w) ∞ with h | h
  · simp [FF_zero h]
  · simp [FF_one h.lt_top]

/-- If the increments of `w` are bounded by those of `g`, then `L(w) ≤ g(1) - g(0)`. -/
lemma len_le {w : C(I, ℝ)} {g : I → ℝ} (h : ∀ s t : I, s ≤ t → |w t - w s| ≤ g t - g s) :
    len w ≤ ENNReal.ofReal (g 1 - g 0) := by
  refine iSup_le fun m => ENNReal.ofReal_le_ofReal ?_
  calc vsum m w ≤ ∑ j ∈ Finset.range (2 ^ m), (g (dy m (j + 1)) - g (dy m j)) :=
        Finset.sum_le_sum fun j _ => h _ _ (dy_mono m j.le_succ)
    _ = g 1 - g 0 := by rw [Finset.sum_range_sub (fun j => g (dy m j)), dy_top, dy_zero]

/-- `L(W_n) ≤ (|x_1| + ⋯ + |x_n|) / √n`. -/
lemma len_rescaled (n : ℕ) (x : ℕ → ℝ) :
    len (rescaled n x) ≤ ENNReal.ofReal ((√n)⁻¹ * ∑ k ∈ Finset.range n, |x k|) := by
  have hr : ∀ k : ℕ, Monotone (ramp k) := fun k a b h => by unfold ramp; gcongr
  have h := len_le (w := rescaled n x)
    (g := fun t => (√n)⁻¹ * ∑ k ∈ Finset.range n, |x k| * ramp k (n * t)) fun s t hst => by
      change |(√n)⁻¹ * _ - (√n)⁻¹ * _| ≤ _
      rw [← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√n)⁻¹),
        add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ => ?_)) (by positivity)
      have h1 : ramp k (n * s) ≤ ramp k (n * t) :=
        hr k (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))
      have h2 : (∑ i ∈ Finset.range (k + 1), x i) - ∑ i ∈ Finset.range k, x i = x k := by
        rw [Finset.sum_range_succ, add_sub_cancel_left]
      change |(_ - _) * _ - (_ - _) * _| ≤ _
      rw [h2, ← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
  refine h.trans (le_of_eq ?_)
  have e1 : ∀ k ∈ Finset.range n, |x k| * ramp k (n * ((1 : I) : ℝ)) = |x k| := by
    intro k hk
    have : (k : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hk
    rw [ramp, min_eq_left (by simp; linarith), max_eq_right zero_le_one, mul_one]
  have e0 : ∀ k ∈ Finset.range n, |x k| * ramp k (n * ((0 : I) : ℝ)) = 0 := by
    intro k _
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [ramp, max_eq_left ((min_le_right _ _).trans (by simp)), mul_zero]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e0, Finset.sum_const_zero, mul_zero, sub_zero]

/-! `prob.brownian.quadratic`, the consequence that is used: Brownian paths have infinite length.
The mean of the sum of `2^m` distances is `c 2^{m/2}` and its variance at most `1`. -/

/-- `E|Z|` for a standard normal variable. -/
def cn : ℝ := ∫ x, |x| ∂(gaussianReal 0 1)

lemma integrable_abs (v : ℝ≥0) : Integrable (fun x : ℝ => |x|) (gaussianReal 0 v) :=
  ((memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl).abs

lemma cn_pos : 0 < cn := by
  have h0 : 0 ≤ cn := integral_nonneg fun x => abs_nonneg x
  refine h0.lt_of_ne fun h => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg x) (integrable_abs 1)).1 h.symm
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h2 : gaussianReal 0 1 ({0}ᶜ) = 0 := by
    refine measure_mono_null (fun x hx => ?_) h1
    simpa using hx
  have h3 := prob_add_prob_compl (μ := gaussianReal 0 1) (measurableSet_singleton (0:ℝ))
  rw [measure_singleton, h2, add_zero] at h3
  exact zero_ne_one h3

lemma mean_abs (v : ℝ≥0) : ∫ x, |x| ∂(gaussianReal 0 v) = √v * cn := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√v)
  have e : NNReal.mk ((√(v:ℝ)) ^ 2) (sq_nonneg _) * 1 = v := by ext; simp
  rw [mul_zero, e] at h
  rw [← h, integral_map (by fun_prop) (by fun_prop), cn, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

/-- The time `j / 2^m`. -/
def tt (m j : ℕ) : ℝ≥0 := (j : ℝ≥0) / 2 ^ m

lemma restr_dy {m j : ℕ} (hj : j ≤ 2 ^ m) (w : Traj) : restr w (dy m j) = w (tt m j) := by
  change w (dy m j : ℝ).toNNReal = _
  congr 1
  have h : (j : ℝ) / 2 ^ m ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hj)⟩
  rw [dy, projIcc_of_mem _ h]
  ext
  rw [Real.coe_toNNReal _ h.1]
  simp [tt]

lemma law_incr (m j : ℕ) : HasLaw (fun w : Traj => w (tt m (j + 1)) - w (tt m j))
    (gaussianReal 0 (1 / 2 ^ m)) wiener := by
  have h := brownian_wiener.hasLaw_sub (tt m (j + 1)) (tt m j)
  convert h using 2
  ext
  change _ = |((tt m (j + 1) : ℝ≥0) : ℝ) - (tt m j : ℝ≥0)|
  have : ((tt m (j + 1) : ℝ≥0) : ℝ) - (tt m j : ℝ≥0) = 1 / 2 ^ m := by
    simp only [tt]; push_cast; ring
  rw [this, abs_of_pos (by positivity)]
  simp

lemma vsum_restr (m : ℕ) (w : Traj) : vsum m (restr w)
    = ∑ j ∈ Finset.range (2 ^ m), |w (tt m (j + 1)) - w (tt m j)| :=
  Finset.sum_congr rfl fun j hj => by
    have := Finset.mem_range.1 hj
    rw [restr_dy (by omega), restr_dy (by omega)]

lemma small (m : ℕ) (K : ℝ) (hK : K < √(2 ^ m) * cn) :
    wiener {w | vsum m (restr w) ≤ K} ≤ ENNReal.ofReal (1 / (√(2 ^ m) * cn - K) ^ 2) := by
  let D : ℕ → Traj → ℝ := fun j w => |w (tt m (j + 1)) - w (tt m j)|
  have hDL : ∀ j, MemLp (D j) 2 wiener := fun j =>
    ((law_incr m j).memLp (memLp_id_gaussianReal' 2 (by simp))).norm
  have hDm : ∀ j, ∫ w, D j w ∂wiener = √(1 / 2 ^ m) * cn := fun j => by
    have := (law_incr m j).integral_comp (f := fun x => |x|) (by fun_prop)
    refine this.trans ((mean_abs _).trans ?_)
    simp
  have hDv : ∀ j, variance (D j) wiener ≤ 1 / 2 ^ m := fun j => by
    refine (variance_le_expectation_sq (hDL j).aestronglyMeasurable).trans (le_of_eq ?_)
    have h1 := (law_incr m j).integral_comp (f := fun x => x ^ 2) (by fun_prop)
    have h2 := variance_id_gaussianReal (μ := 0) (v := 1 / 2 ^ m)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h2
    have h3 : ∀ w, (D j ^ 2) w = (w (tt m (j + 1)) - w (tt m j)) ^ 2 := fun w => sq_abs _
    simp_rw [h3]
    refine h1.trans (h2.trans ?_)
    simp
  let S : Traj → ℝ := ∑ j ∈ Finset.range (2 ^ m), D j
  have hSL : MemLp S 2 wiener := memLp_finsetSum' _ fun j _ => hDL j
  have hSe : ∀ w, S w = vsum m (restr w) := fun w => by
    rw [vsum_restr]; exact Finset.sum_apply _ _ _
  have hind : iIndepFun D wiener := by
    have hmono : Monotone (tt m) := fun i j h => by unfold tt; gcongr
    exact (brownian_wiener.hasIndepIncrements.nat hmono).comp (fun _ x => |x|)
      fun _ => measurable_norm
  have hSv : variance S wiener ≤ 1 := by
    rw [IndepFun.variance_sum (fun j _ => hDL j) fun i _ j _ hij => hind.indepFun hij]
    refine (Finset.sum_le_sum fun j _ => hDv j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; field_simp
  have hSm : ∫ w, S w ∂wiener = √(2 ^ m) * cn := by
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum _ fun j _ => (hDL j).integrable one_le_two]
    simp_rw [hDm]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    congr 1
    have h2 : (0 : ℝ) < √(2 ^ m) := by positivity
    have h3 : √(2 ^ m : ℝ) * √(2 ^ m) = 2 ^ m := Real.mul_self_sqrt (by positivity)
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    push_cast
    field_simp
    linarith
  have hpos : 0 < √(2 ^ m) * cn - K := by linarith
  calc wiener {w | vsum m (restr w) ≤ K}
      ≤ wiener {w | √(2 ^ m) * cn - K ≤ |S w - ∫ w, S w ∂wiener|} := by
        refine measure_mono fun w hw => ?_
        have h1 : vsum m (restr w) ≤ K := hw
        change √(2 ^ m) * cn - K ≤ |S w - ∫ w, S w ∂wiener|
        rw [hSm, hSe, abs_sub_comm]
        exact (by linarith : _ ≤ √(2 ^ m) * cn - vsum m (restr w)).trans (le_abs_self _)
    _ ≤ ENNReal.ofReal (variance S wiener / (√(2 ^ m) * cn - K) ^ 2) :=
        meas_ge_le_variance_div_sq hSL hpos
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)

/-- Almost surely `L(B) = ∞`. -/
lemma len_brownian : ∀ᵐ w ∂wiener, len (restr w) = ∞ := by
  have key : ∀ K : ℕ, wiener {w | len (restr w) ≤ ENNReal.ofReal K} = 0 := by
    intro K
    have hs : Tendsto (fun m : ℕ => √(2 ^ m : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have ha : Tendsto (fun m : ℕ => √(2 ^ m : ℝ) * cn) atTop atTop := hs.atTop_mul_const cn_pos
    have hb : Tendsto (fun m : ℕ => √(2 ^ m : ℝ) * cn - K) atTop atTop :=
      tendsto_atTop_add_const_right _ (-(K : ℝ)) ha
    have hc : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / (√(2 ^ m) * cn - K) ^ 2)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal
        (((tendsto_pow_atTop two_ne_zero).comp hb).const_div_atTop 1)
      simpa using this
    refine le_antisymm (ge_of_tendsto hc ?_) zero_le
    filter_upwards [ha.eventually_gt_atTop (K : ℝ)] with m hm
    refine le_trans (measure_mono fun w hw => ?_) (small m K hm)
    have h1 : ENNReal.ofReal (vsum m (restr w)) ≤ ENNReal.ofReal K :=
      (le_iSup (fun m => ENNReal.ofReal (vsum m (restr w))) m).trans hw
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg K)).1 h1
  have h : ∀ᵐ w ∂wiener, ∀ K : ℕ, ¬ len (restr w) ≤ ENNReal.ofReal K :=
    ae_all_iff.2 fun K => by
      refine ae_iff.2 ?_
      simpa using key K
  filter_upwards [h] with w hw
  by_contra hc
  obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt hc
  exact hw K (by simpa using hK.le)

/-! Near each continuous function there are functions of finite and of infinite length. -/

lemma dense_finite (w : C(I, ℝ)) {ε : ℝ} (hε : 0 < ε) : ∃ v, dist v w < ε ∧ len v < ∞ := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 w ε hε
  refine ⟨p.toContinuousMapOn _, by rwa [dist_eq_norm], ?_⟩
  have hp1 : ContDiff ℝ 1 (fun x : ℝ => p.eval x) := by
    simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) p 1
  obtain ⟨K, hK⟩ := hp1.contDiffOn.exists_lipschitzOnWith
    (s := Icc (0:ℝ) 1) one_ne_zero (convex_Icc 0 1) isCompact_Icc
  refine lt_of_le_of_lt (len_le (g := fun t => K * (t : ℝ)) fun s t hst => ?_) ENNReal.ofReal_lt_top
  have h := hK.dist_le_mul (t : ℝ) t.2 (s : ℝ) s.2
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (show (s : ℝ) ≤ t from hst))] at h
  rw [← mul_sub]
  simpa using h

lemma vsum_add (m : ℕ) (v w : C(I, ℝ)) : vsum m v ≤ vsum m (w + v) + vsum m w := by
  rw [vsum, vsum, vsum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [add_apply]
  have := abs_sub (w (dy m (j + 1)) + v (dy m (j + 1)) - (w (dy m j) + v (dy m j)))
    (w (dy m (j + 1)) - w (dy m j))
  convert this using 2
  ring

lemma vsum_smul (m : ℕ) (c : ℝ) (v : C(I, ℝ)) : vsum m (c • v) = |c| * vsum m v := by
  rw [vsum, vsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, smul_apply, ← smul_sub, smul_eq_mul, abs_mul]

lemma dense_infinite (w : C(I, ℝ)) {ε : ℝ} (hε : 0 < ε) : ∃ v, dist v w < ε ∧ len v = ∞ := by
  rcases eq_or_ne (len w) ∞ with h | h
  · exact ⟨w, by rwa [dist_self], h⟩
  obtain ⟨b, hb⟩ := len_brownian.exists
  set u := restr b
  set c : ℝ := ε / (2 * (‖u‖ + 1)) with hc
  have hu : 0 ≤ ‖u‖ := norm_nonneg u
  have hc0 : 0 < c := by positivity
  refine ⟨w + c • u, ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc0.le, hc,
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  · have h1 : ENNReal.ofReal c * len u ≤ len (w + c • u) + len w := by
      rw [len, ENNReal.mul_iSup]
      refine iSup_le fun m => ?_
      rw [← ENNReal.ofReal_mul hc0.le]
      have h2 := vsum_add m (c • u) w
      rw [vsum_smul, abs_of_pos hc0] at h2
      refine (ENNReal.ofReal_le_ofReal h2).trans (ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_))
      · exact le_iSup (fun m => ENNReal.ofReal (vsum m (w + c • u))) m
      · exact le_iSup (fun m => ENNReal.ofReal (vsum m w)) m
    rw [hb, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc0).ne', top_le_iff] at h1
    exact (ENNReal.add_eq_top.1 h1).resolve_right h

/-- The function `F` is continuous at no point. -/
lemma not_continuousAt (w : C(I, ℝ)) : ¬ ContinuousAt FF w := by
  intro h
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 h (1 / 2) (by norm_num)
  obtain ⟨a, ha, ha'⟩ := dense_finite w hδ
  obtain ⟨b, hb, hb'⟩ := dense_infinite w hδ
  have h1 := h ha
  have h2 := h hb
  rw [FF_one ha', Real.dist_eq, abs_lt] at h1
  rw [FF_zero hb', Real.dist_eq, abs_lt] at h2
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- `prob.donsker.false-all-functionals.witness`: the bounded Borel function `F` is `1` at every
path of a walk and almost surely `0` at a Brownian path, so `E(F(W_n))` does not converge to
`E(F(B))`; and `F` is continuous at no point. -/
theorem witness : Measurable FF ∧ (∀ w, |FF w| ≤ 1) ∧ (∀ w, ¬ ContinuousAt FF w) ∧
    ∀ {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
      [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) {B : ℝ≥0 → Ω' → ℝ}, IsBrownianReal B P' →
      ∀ hc : ∀ ω, Continuous (B · ω),
      (∀ n, ∫ ω, FF (rescaled n fun i => X i ω) ∂P = 1) ∧
      ∫ ω, FF (restr (path B hc ω)) ∂P' = 0 ∧
      ¬ Tendsto (fun n => ∫ ω, FF (rescaled n fun i => X i ω) ∂P) atTop
        (𝓝 (∫ ω, FF (restr (path B hc ω)) ∂P')) := by
  refine ⟨measurable_FF, FF_bound, not_continuousAt, ?_⟩
  intro Ω Ω' _ _ P P' _ X B hB hc
  have h1 : ∀ n, ∫ ω, FF (rescaled n fun i => X i ω) ∂P = 1 := fun n => by
    simp_rw [fun ω => FF_one ((len_rescaled n fun i => X i ω).trans_lt ENNReal.ofReal_lt_top)]
    simp
  have h2 : ∫ ω, FF (restr (path B hc ω)) ∂P' = 0 := by
    have hL := law_path hB.toIsPreBrownianReal hc
    rw [show ∫ ω, FF (restr (path B hc ω)) ∂P' = ∫ w, FF (restr w) ∂wiener from
      hL.integral_comp (measurable_FF.comp measurable_restr).aestronglyMeasurable]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [len_brownian] with w hw using FF_zero hw
  refine ⟨h1, h2, ?_⟩
  simp_rw [h1, h2]
  intro h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- The claim `prob.donsker.false-all-functionals` is false: there are such steps and such a
Brownian motion. -/
theorem refuted : ¬ ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω)
    (P' : Measure Ω') [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (B : ℝ≥0 → Ω' → ℝ),
    (∀ i, AEMeasurable (X i) P) → iIndepFun X P → (∀ i, IdentDistrib (X i) (X 0) P P) →
    ∫ ω, X 0 ω ∂P = 0 → ∫ ω, X 0 ω ^ 2 ∂P = 1 → IsBrownianReal B P' →
    ∀ (hc : ∀ ω, Continuous (B · ω)) (F : C(I, ℝ) → ℝ), Measurable F → (∃ K, ∀ w, |F w| ≤ K) →
    Tendsto (fun n => ∫ ω, F (rescaled n fun i => X i ω) ∂P) atTop
      (𝓝 (∫ ω, F (restr (path B hc ω)) ∂P')) := by
  intro h
  have hp := fun i => measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at hv
  refine (witness.2.2.2 (P := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
    (fun i x => x i) brownian_wiener fun w => w.continuous).2.2
    (h _ _ _ _ _ _ (fun i => (measurable_pi_apply i).aemeasurable) ?_ (fun i => ?_) ?_ ?_
      brownian_wiener _ FF measurable_FF ⟨1, FF_bound⟩)
  · exact iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
      fun _ => measurable_id
  · exact ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hp i).map_eq.trans (hp 0).map_eq.symm⟩
  · have := (hp 0).hasLaw.integral_comp (f := fun x : ℝ => x) (by fun_prop)
    exact this.trans (by simp)
  · have := (hp 0).hasLaw.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
    exact this.trans (hv.trans (by simp))

end Arche.Lessons.ProbDonsker.Functionals

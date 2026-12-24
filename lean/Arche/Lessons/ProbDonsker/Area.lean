import Arche.Lessons.ProbDonsker.Donsker
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! The area under a random walk, `x.prob.donsker.area.solution`. -/

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped NNReal ENNReal
noncomputable section
namespace Arche.Lessons.ProbDonsker.Area
open Shared Exit Donsker

/-- `Φ(w) = ∫₀¹ w(t) dt`. -/
def area (w : C(I, ℝ)) : ℝ := ∫ t in (0 : ℝ)..1, w (projIcc 0 1 zero_le_one t)

lemma cont_proj (w : C(I, ℝ)) : Continuous fun t : ℝ => w (projIcc 0 1 zero_le_one t) :=
  w.continuous.comp continuous_projIcc

lemma area_dist (w w' : C(I, ℝ)) : |area w - area w'| ≤ dist w w' := by
  rw [area, area, ← intervalIntegral.integral_sub ((cont_proj w).intervalIntegrable _ _)
    ((cont_proj w').intervalIntegrable _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := dist w w') (f := fun t => w (projIcc 0 1 zero_le_one t) - w' (projIcc 0 1 zero_le_one t))
    fun t _ => (Real.dist_eq _ _).symm.trans_le
      (ContinuousMap.dist_apply_le_dist (f := w) (g := w') _)
  rwa [sub_zero, abs_one, mul_one] at h

lemma continuous_area : Continuous area := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun w w' => ?_).continuous
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  exact area_dist w w'

/-- Step 1: the integral over `[k/n, (k+1)/n]`. -/
lemma area_piece {n k : ℕ} (hk : k < n) (s : ℕ → ℝ) :
    ∫ t in ((k : ℕ) / n : ℝ)..((k + 1 : ℕ) / n : ℝ), polygon n s (projIcc 0 1 zero_le_one t)
      = (s k + s (k + 1)) / (2 * n * √n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have hq : (0 : ℝ) < √n := Real.sqrt_pos.2 hn
  set a := (√n)⁻¹ * s k with ha
  set b := (√n)⁻¹ * s (k + 1) with hb
  have hle : (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n := by gcongr; simp
  have h1 : EqOn (fun t : ℝ => polygon n s (projIcc 0 1 zero_le_one t))
      (fun t => a + (b - a) * (n * t - k)) (uIcc (k / n : ℝ) ((k + 1 : ℕ) / n)) := by
    intro t ht
    rw [uIcc_of_le hle] at ht
    have t1 : (k : ℝ) ≤ n * t := by have := (div_le_iff₀ hn).1 ht.1; linarith
    have t2 : n * t ≤ k + 1 := by
      have := (le_div_iff₀ hn).1 ht.2; push_cast at this; linarith
    have hkn : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have hI : t ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact (by positivity : (0 : ℝ) ≤ k / n).trans ht.1
      · nlinarith
    simp only [projIcc_of_mem _ hI]
    rw [polygon_linear s hk (t := ⟨t, hI⟩) t1 t2]
    ring
  rw [intervalIntegral.integral_congr h1]
  have hd : ∀ t ∈ uIcc (k / n : ℝ) ((k + 1 : ℕ) / n), HasDerivAt
      (fun t : ℝ => a * t + (b - a) * (n * t ^ 2 / 2 - k * t)) (a + (b - a) * (n * t - k)) t := by
    intro t _
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun t : ℝ => a * t + (b - a) * (n * t ^ 2 / 2 - k * t))
        (a * 1 + (b - a) * (n * (2 * t) / 2 - k * 1)) t :=
      ((hasDerivAt_id' t).const_mul a).add ((((hp.const_mul (n : ℝ)).div_const 2).sub
        ((hasDerivAt_id' t).const_mul (k : ℝ))).const_mul (b - a))
    refine h2.congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ => a + (b - a) * (n * t - k)).intervalIntegrable _ _),
    ha, hb]
  push_cast
  field_simp
  ring

/-- Step 1: the sum of the positions is `∫ W_n` and a small remainder. -/
lemma sum_eq {n : ℕ} (hn : 0 < n) {s : ℕ → ℝ} (h0 : s 0 = 0) :
    (∑ k ∈ Finset.range n, s (k + 1)) / (n : ℝ) ^ (3 / 2 : ℝ)
      = area (polygon n s) + s n / (2 * (n * √n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (0 : ℝ) < √n := Real.sqrt_pos.2 hn'
  have hp : (n : ℝ) ^ (3 / 2 : ℝ) = n * √n := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn',
      Real.rpow_one]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := n) (μ := volume)
    (f := fun t : ℝ => polygon n s (projIcc 0 1 zero_le_one t)) (a := fun k : ℕ => (k : ℝ) / n)
    fun k _ => (cont_proj _).intervalIntegrable _ _
  rw [Finset.sum_congr rfl fun k hk => area_piece (Finset.mem_range.1 hk) s, Nat.cast_zero,
    zero_div, div_self hn'.ne', ← Finset.sum_div, Finset.sum_add_distrib] at hsum
  have h1 : ∑ k ∈ Finset.range n, s k = ∑ k ∈ Finset.range n, s (k + 1) - s n := by
    have h2 := Finset.sum_range_succ s n
    rw [Finset.sum_range_succ', h0] at h2
    linarith
  rw [hp, area, ← hsum, h1]
  field_simp
  ring

/-! Step 2: the integral of Brownian motion. -/

/-- Lebesgue measure on `[0,1]`. -/
def lam : Measure ℝ := volume.restrict (Ioc 0 1)

instance : IsProbabilityMeasure lam := ⟨by simp [lam]⟩

lemma ae_lam : ∀ᵐ t ∂lam, t ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc

/-- `Y = ∫₀¹ B_t dt`. -/
def Y (w : Traj) : ℝ := ∫ t, w (t : ℝ).toNNReal ∂lam

lemma area_restr (w : Traj) : area (restr w) = Y w := by
  rw [area, intervalIntegral.integral_of_le zero_le_one, Y, lam]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  simp only [projIcc_of_mem _ (Ioc_subset_Icc_self ht)]
  rfl

/-- The right end `⌈mt⌉ / m` of the interval that contains `t`. -/
def gm (m : ℕ) (t : ℝ) : ℝ≥0 := (⌈(m : ℝ) * t⌉₊ : ℝ≥0) / m

lemma measurable_gm (m : ℕ) : Measurable (gm m) :=
  ((measurable_from_top (f := fun j : ℕ => (j : ℝ≥0))).comp
    (Nat.measurable_ceil.comp (measurable_id.const_mul (m : ℝ)))).div_const _

lemma gm_bounds {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    t ≤ gm m t ∧ (gm m t : ℝ) ≤ t + 1 / m ∧ gm m t ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : (gm m t : ℝ) = (⌈(m : ℝ) * t⌉₊ : ℝ) / m := by simp [gm]
  refine ⟨?_, ?_, ?_⟩
  · rw [e, le_div_iff₀ hm', mul_comm]; exact Nat.le_ceil _
  · rw [e, div_le_iff₀ hm', add_mul, one_div_mul_cancel hm'.ne', mul_comm t]
    exact (Nat.ceil_lt_add_one (mul_nonneg hm'.le ht.1.le)).le
  · rw [← NNReal.coe_le_coe, e, NNReal.coe_one, div_le_one hm']
    have : ⌈(m : ℝ) * t⌉₊ ≤ m := Nat.ceil_le.2 (by nlinarith [ht.2])
    exact_mod_cast this

/-- `Y_m = (B_{1/m} + ⋯ + B_{m/m}) / m`. -/
def Ym (m : ℕ) (w : Traj) : ℝ := (1 / m : ℝ) * ∑ j ∈ Finset.range m, w ((j + 1 : ℕ) / m)

/-- A path is bounded on `[0,1]`. -/
lemma path_bdd (w : Traj) : ∃ C, ∀ t : ℝ≥0, t ≤ 1 → |w t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).exists_bound_of_continuousOn
    w.continuous.continuousOn
  exact ⟨C, fun t ht => hC t ⟨zero_le, ht⟩⟩

lemma meas_joint : Measurable (fun p : Traj × ℝ => p.1 p.2.toNNReal) :=
  measurable_eval.comp (f := fun p : Traj × ℝ => (p.2.toNNReal, p.1))
    ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)

lemma meas_joint_gm (m : ℕ) : Measurable (fun p : Traj × ℝ => p.1 (gm m p.2)) :=
  measurable_eval.comp (f := fun p : Traj × ℝ => (gm m p.2, p.1))
    (((measurable_gm m).comp measurable_snd).prodMk measurable_fst)

lemma memLp_path (w : Traj) : MemLp (fun t : ℝ => w t.toNNReal) 2 lam := by
  obtain ⟨C, hC⟩ := path_bdd w
  refine MemLp.of_bound (meas_joint.comp (measurable_const.prodMk measurable_id)
    : Measurable fun t : ℝ => w t.toNNReal).aestronglyMeasurable C ?_
  filter_upwards [ae_lam] with t ht using hC _ (Real.toNNReal_le_one.2 ht.2)

lemma memLp_path_gm {m : ℕ} (hm : 0 < m) (w : Traj) : MemLp (fun t : ℝ => w (gm m t)) 2 lam := by
  obtain ⟨C, hC⟩ := path_bdd w
  refine MemLp.of_bound ((meas_joint_gm m).comp (measurable_const.prodMk measurable_id)
    : Measurable fun t : ℝ => w (gm m t)).aestronglyMeasurable C ?_
  filter_upwards [ae_lam] with t ht using hC _ (gm_bounds hm ht).2.2

/-- `Y_m` is the integral of the step function. -/
lemma Ym_eq {m : ℕ} (hm : 0 < m) (w : Traj) : Ym m w = ∫ t, w (gm m t) ∂lam := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hle : ∀ k : ℕ, (k : ℝ) / m ≤ ((k + 1 : ℕ) : ℝ) / m := fun k => by gcongr; simp
  have hcon : ∀ k : ℕ, EqOn (fun t : ℝ => w (gm m t)) (fun _ => w ((k + 1 : ℕ) / m))
      (Ioc ((k : ℝ) / m) (((k + 1 : ℕ) : ℝ) / m)) := by
    intro k t ht
    have h1 := (div_lt_iff₀ hm').1 ht.1
    have h2 := (le_div_iff₀ hm').1 ht.2
    have : ⌈(m : ℝ) * t⌉₊ = k + 1 := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero k)]
      rw [mul_comm] at h1 h2
      exact ⟨by simpa using h1, h2⟩
    simp only [gm, this]
  have hpiece : ∀ k : ℕ, ∫ t in ((k : ℝ) / m)..(((k + 1 : ℕ) : ℝ) / m), w (gm m t)
      = (1 / m : ℝ) * w ((k + 1 : ℕ) / m) := by
    intro k
    rw [intervalIntegral.integral_of_le (hle k), setIntegral_congr_fun measurableSet_Ioc (hcon k),
      ← intervalIntegral.integral_of_le (hle k), intervalIntegral.integral_const, smul_eq_mul]
    congr 1
    push_cast; field_simp; ring
  have hint : ∀ k < m, IntervalIntegrable (fun t : ℝ => w (gm m t)) volume ((k : ℝ) / m)
      (((k + 1 : ℕ) : ℝ) / m) := by
    intro k _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hle k)]
    exact (integrableOn_const (C := w ((k + 1 : ℕ) / m)) (by simp)).congr_fun
      (fun t ht => (hcon k ht).symm) measurableSet_Ioc
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (a := fun k : ℕ => (k : ℝ) / m) hint
  simp only [hpiece] at h
  rw [← Finset.mul_sum, Nat.cast_zero, zero_div, div_self hm'.ne',
    intervalIntegral.integral_of_le zero_le_one] at h
  exact h

lemma measurable_Y : Measurable Y :=
  (meas_joint.stronglyMeasurable.integral_prod_right'
    (f := fun p : Traj × ℝ => p.1 p.2.toNNReal)).measurable

lemma measurable_Ym (m : ℕ) : Measurable (Ym m) :=
  (Finset.measurable_fun_sum _ fun _ _ => ContinuousMap.measurable_eval _).const_mul _

/-- `E((B_s - B_t)²) = |s - t|`. -/
lemma sq_incr (s t : ℝ≥0) : ∫⁻ w : Traj, ENNReal.ofReal ((w s - w t) ^ 2) ∂wiener
    = ENNReal.ofReal |(s : ℝ) - t| := by
  have hL := brownian_wiener.hasLaw_sub s t
  have h2 := variance_id_gaussianReal (μ := 0) (v := nnDist (s : ℝ) t)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h2
  have h1 := hL.lintegral_comp (f := fun x => ENNReal.ofReal (x ^ 2)) (by fun_prop)
  refine h1.trans ?_
  refine (ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ => x ^ 2)
    (memLp_id_gaussianReal' (μ := 0) (v := nnDist (s : ℝ) t) 2 (by simp)).integrable_sq
    (ae_of_all _ fun x => sq_nonneg _)).symm.trans ?_
  exact congrArg ENNReal.ofReal (h2.trans rfl)

/-- `E((Y_m - Y)²) ≤ 1/m`, by the inequality of Cauchy and Schwarz. -/
lemma close_L2 {m : ℕ} (hm : 0 < m) :
    ∫⁻ w, ENNReal.ofReal ((Ym m w - Y w) ^ 2) ∂wiener ≤ ENNReal.ofReal (1 / m) := by
  have hD : Measurable (fun p : Traj × ℝ => ENNReal.ofReal ((p.1 (gm m p.2) - p.1 p.2.toNNReal) ^ 2))
    := (((meas_joint_gm m).sub meas_joint).pow_const 2).ennreal_ofReal
  calc ∫⁻ w, ENNReal.ofReal ((Ym m w - Y w) ^ 2) ∂wiener
      ≤ ∫⁻ w, ∫⁻ t, ENNReal.ofReal ((w (gm m t) - w t.toNNReal) ^ 2) ∂lam ∂wiener := by
        refine lintegral_mono fun w => ?_
        have h1 := (memLp_path_gm hm w).sub (memLp_path w)
        have h2 := variance_nonneg (fun t : ℝ => w (gm m t) - w t.toNNReal) lam
        rw [show (fun t : ℝ => w (gm m t) - w t.toNNReal)
          = (fun t : ℝ => w (gm m t)) - fun t : ℝ => w t.toNNReal from rfl, variance_eq_sub h1] at h2
        rw [Ym_eq hm, Y, ← integral_sub ((memLp_path_gm hm w).integrable one_le_two)
          ((memLp_path w).integrable one_le_two)]
        exact (ENNReal.ofReal_le_ofReal (sub_nonneg.1 h2)).trans (ofReal_integral_eq_lintegral_ofReal
          (f := fun t : ℝ => (w (gm m t) - w t.toNNReal) ^ 2) h1.integrable_sq
          (ae_of_all _ fun t => sq_nonneg _)).le
    _ = ∫⁻ t, ∫⁻ w, ENNReal.ofReal ((w (gm m t) - w t.toNNReal) ^ 2) ∂wiener ∂lam :=
        lintegral_lintegral_swap hD.aemeasurable
    _ ≤ ∫⁻ _t, ENNReal.ofReal (1 / m) ∂lam := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_lam] with t ht
        rw [sq_incr, Real.coe_toNNReal _ ht.1.le]
        obtain ⟨h1, h2, -⟩ := gm_bounds hm ht
        exact ENNReal.ofReal_le_ofReal (by rw [abs_of_nonneg (by linarith)]; linarith)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

lemma memLp_Ym (m : ℕ) : MemLp (Ym m) 2 wiener :=
  (memLp_finsetSum _ fun _ _ => memLp_wiener _).const_mul _

lemma memLp_diff {m : ℕ} (hm : 0 < m) : MemLp (fun w => Ym m w - Y w) 2 wiener := by
  have hms : Measurable (fun w => Ym m w - Y w) := (measurable_Ym m).sub measurable_Y
  refine (memLp_two_iff_integrable_sq hms.aestronglyMeasurable).2
    ⟨(hms.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)]
  exact (close_L2 hm).trans_lt ENNReal.ofReal_lt_top

lemma memLp_Y : MemLp Y 2 wiener := by
  have := (memLp_Ym 1).sub (memLp_diff one_pos)
  convert this using 1
  ext w; simp

lemma close_L2' {m : ℕ} (hm : 0 < m) : ∫ w, (Ym m w - Y w) ^ 2 ∂wiener ≤ 1 / m := by
  have h := close_L2 hm
  rw [← ofReal_integral_eq_lintegral_ofReal (memLp_diff hm).integrable_sq
    (ae_of_all _ fun _ => sq_nonneg _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

/-- `E(B_s B_t) = min(s,t)`. -/
lemma cov (s t : ℝ≥0) : ∫ w : Traj, w s * w t ∂wiener = min (s : ℝ) t := by
  have h := brownian_wiener.covariance_eval s t
  rw [covariance_eq_sub (memLp_wiener s) (memLp_wiener t), brownian_wiener.integral_eval,
    zero_mul, sub_zero] at h
  exact h.trans (by simp)

/-- The mean of `Z Y` is an integral over `[0,1]`. -/
lemma mean_mul_Y {Z : Traj → ℝ} (hZ : MemLp Z 2 wiener) :
    ∫ w, Z w * Y w ∂wiener = ∫ s, ∫ w : Traj, Z w * w s.toNNReal ∂wiener ∂lam := by
  have h1 : Integrable (fun p : Traj × ℝ => p.1 p.2.toNNReal ^ 2) (wiener.prod lam) := by
    rw [integrable_prod_iff' (meas_joint.pow_const 2).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun t => (memLp_wiener t.toNNReal).integrable_sq, ?_⟩
    have e : (fun t : ℝ => ∫ w : Traj, ‖w t.toNNReal ^ 2‖ ∂wiener) = fun t => (t.toNNReal : ℝ) := by
      ext t
      simp only [norm_pow, Real.norm_eq_abs, sq_abs]
      exact integral_sq_wiener _
    change Integrable (fun t : ℝ => ∫ w : Traj, ‖w t.toNNReal ^ 2‖ ∂wiener) lam
    rw [e]
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [ae_lam] with t ht
    rw [Real.coe_toNNReal _ ht.1.le, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have h2 : MemLp (fun p : Traj × ℝ => p.1 p.2.toNNReal) 2 (wiener.prod lam) :=
    (memLp_two_iff_integrable_sq meas_joint.aestronglyMeasurable).2 h1
  have h3 : MemLp (fun p : Traj × ℝ => Z p.1) 2 (wiener.prod lam) :=
    hZ.comp_measurePreserving measurePreserving_fst
  have h4 : Integrable (fun p : Traj × ℝ => Z p.1 * p.1 p.2.toNNReal) (wiener.prod lam) :=
    h3.integrable_mul h2
  calc ∫ w, Z w * Y w ∂wiener = ∫ w, ∫ s, Z w * w s.toNNReal ∂lam ∂wiener :=
        integral_congr_ae (ae_of_all _ fun w => (integral_const_mul _ _).symm)
    _ = _ := integral_integral_swap (f := fun (w : Traj) (s : ℝ) => Z w * w s.toNNReal) h4

/-- `E(Y²) = ∫∫ min(s,t) ds dt = 1/3`. -/
lemma var_Y : ∫ w, Y w ^ 2 ∂wiener = 1 / 3 := by
  have h1 : ∀ t ∈ Ioc (0 : ℝ) 1, ∫ w : Traj, Y w * w t.toNNReal ∂wiener = t - t ^ 2 / 2 := by
    intro t ht
    simp_rw [mul_comm (Y _)]
    rw [mean_mul_Y (memLp_wiener _)]
    simp_rw [cov]
    have e : ∫ s, min ((t.toNNReal : ℝ≥0) : ℝ) (s.toNNReal : ℝ≥0) ∂lam
        = ∫ s in (0 : ℝ)..1, min t s := by
      rw [intervalIntegral.integral_of_le zero_le_one, lam]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      simp only [Real.coe_toNNReal _ hs.1.le, Real.coe_toNNReal _ ht.1.le]
    have hc : ∀ a b : ℝ, IntervalIntegrable (fun s => min t s) volume a b := fun a b =>
      (by fun_prop : Continuous fun s => min t s).intervalIntegrable a b
    rw [e, ← intervalIntegral.integral_add_adjacent_intervals (hc 0 t) (hc t 1)]
    have e1 : ∫ s in (0 : ℝ)..t, min t s = ∫ s in (0 : ℝ)..t, s :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht.1.le] at hs; exact min_eq_right hs.2
    have e2 : ∫ s in t..1, min t s = ∫ _s in t..1, t :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht.2] at hs; exact min_eq_left hs.1
    rw [e1, e2, integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp_rw [pow_two (Y _)]
  rw [mean_mul_Y memLp_Y, lam, setIntegral_congr_fun measurableSet_Ioc h1,
    ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_sub (by simp) ((by fun_prop :
    Continuous fun t : ℝ => t ^ 2 / 2).intervalIntegrable _ _), integral_id,
    intervalIntegral.integral_div, integral_pow]
  norm_num

/-- `Y_m` is Gaussian, as a linear combination of values of `B`. -/
lemma law_Ym (m : ℕ) : HasLaw (Ym m) (gaussianReal 0 (∫ w, Ym m w ^ 2 ∂wiener).toNNReal) wiener := by
  have h1 := (brownian_wiener.isGaussianProcess.comp_right
    (fun j : ℕ => ((j + 1 : ℕ) : ℝ≥0) / m)).smul (fun _ => (1 / m : ℝ))
  have h2 : HasGaussianLaw (∑ j ∈ Finset.range m,
      fun w : Traj => (1 / m : ℝ) • w (((j + 1 : ℕ) : ℝ≥0) / m)) wiener := h1.hasGaussianLaw_sum
  have e : (∑ j ∈ Finset.range m, fun w : Traj => (1 / m : ℝ) • w (((j + 1 : ℕ) : ℝ≥0) / m))
      = Ym m := by
    ext w; simp [Ym, Finset.mul_sum]
  have h3 : HasGaussianLaw (Ym m) wiener := by
    rw [← e]; exact h2
  have h4 : ∫ w, Ym m w ∂wiener = 0 := by
    simp only [Ym]
    rw [integral_const_mul, integral_finsetSum _ fun j _ => brownian_wiener.integrable_eval _]
    simp [brownian_wiener.integral_eval]
  refine ⟨(measurable_Ym m).aemeasurable, ?_⟩
  rw [h3.map_eq_gaussianReal, h4, variance_of_integral_eq_zero (measurable_Ym m).aemeasurable h4]

/-- `E(Y_m²) → E(Y²)`. -/
lemma var_tendsto : Tendsto (fun m => ∫ w, Ym m w ^ 2 ∂wiener) atTop (𝓝 (1 / 3)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun m : ℕ => 1 / (m : ℝ) + (4 / 3) * (1 / √(m : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => 1 / √(m : ℝ)) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop 1
    simpa using tendsto_one_div_atTop_nhds_zero_nat.add (h1.const_mul (4 / 3))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : (0 : ℝ) < √m := Real.sqrt_pos.2 hm'
  have hqq : √(m : ℝ) * √m = m := Real.mul_self_sqrt hm'.le
  have hR := memLp_diff hm
  have i1 : Integrable (fun w => (Ym m w - Y w) ^ 2) wiener := hR.integrable_sq
  have i2 : Integrable (fun w => Y w ^ 2) wiener := memLp_Y.integrable_sq
  have i3 : Integrable (fun w => Y w * (Ym m w - Y w)) wiener := memLp_Y.integrable_mul hR
  have e : ∫ w, Ym m w ^ 2 ∂wiener - 1 / 3
      = ∫ w, (Ym m w - Y w) ^ 2 ∂wiener + 2 * ∫ w, Y w * (Ym m w - Y w) ∂wiener := by
    rw [← var_Y, ← integral_const_mul, ← integral_add i1 (i3.const_mul 2),
      ← integral_sub (memLp_Ym m).integrable_sq i2]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    ring
  have hcs : |2 * ∫ w, Y w * (Ym m w - Y w) ∂wiener|
      ≤ (1 / √m) * (1 / 3) + √m * ∫ w, (Ym m w - Y w) ^ 2 ∂wiener := by
    rw [← var_Y, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i2.const_mul _) (i1.const_mul _)]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae (i3.const_mul 2).abs
      ((i2.const_mul _).add (i1.const_mul _)) (ae_of_all _ fun w => ?_))
    change |2 * (Y w * (Ym m w - Y w))| ≤ 1 / √m * Y w ^ 2 + √m * (Ym m w - Y w) ^ 2
    have h1 : 1 / √m * Y w ^ 2 + √m * (Ym m w - Y w) ^ 2
        = 1 / √m * ((Y w) ^ 2 + (√m * (Ym m w - Y w)) ^ 2) := by
      field_simp
    have h2 : |2 * (Y w * (Ym m w - Y w))| = 1 / √m * |2 * Y w * (√m * (Ym m w - Y w))| := by
      rw [show 2 * Y w * (√m * (Ym m w - Y w)) = √m * (2 * (Y w * (Ym m w - Y w))) by ring,
        abs_mul √(m : ℝ), abs_of_pos hq]
      field_simp
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (Y w + √m * (Ym m w - Y w)),
      sq_nonneg (Y w - √m * (Ym m w - Y w))]
  have hc := close_L2' hm
  have hc0 : 0 ≤ ∫ w, (Ym m w - Y w) ^ 2 ∂wiener := integral_nonneg fun _ => sq_nonneg _
  have h5 : √m * ∫ w, (Ym m w - Y w) ^ 2 ∂wiener ≤ 1 / √m := by
    refine (mul_le_mul_of_nonneg_left hc hq.le).trans (le_of_eq ?_)
    rw [mul_one_div, div_eq_div_iff hm'.ne' hq.ne', one_mul, hqq]
  rw [e, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg hc0]
  linarith

/-- If the variances converge, so do the characteristic functions of normal variables. -/
lemma char_tendsto {v : ℕ → ℝ≥0} {v₀ : ℝ≥0} (h : Tendsto (fun m => (v m : ℝ)) atTop (𝓝 v₀))
    (t : ℝ) : Tendsto (fun m => charFun (gaussianReal 0 (v m)) t) atTop
      (𝓝 (charFun (gaussianReal 0 v₀) t)) := by
  simp_rw [charFun_gaussianReal]
  have h1 : Tendsto (fun m => ((v m : ℝ) : ℂ)) atTop (𝓝 ((v₀ : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp h
  exact (Complex.continuous_exp.tendsto _).comp
    (tendsto_const_nhds.sub ((h1.mul_const _).div_const _))

/-- Step 2: `∫₀¹ B_t dt` is normally distributed with mean `0` and variance `1/3`. -/
theorem law_Y : HasLaw Y (gaussianReal 0 (1 / 3)) wiener := by
  refine ⟨measurable_Y.aemeasurable, Measure.ext_of_charFun (funext fun t => ?_)⟩
  -- `E|Y_m - Y| → 0`, so the characteristic functions converge
  have hdis : TendstoInDistribution Ym atTop Y (fun _ => wiener) wiener := by
    refine TendstoInMeasure.tendstoInDistribution_of_aemeasurable ?_
      (fun m => (measurable_Ym m).aemeasurable) measurable_Y.aemeasurable
    refine tendstoInMeasure_iff_norm.2 fun ε hε => ?_
    have hb : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / m) / ENNReal.ofReal (ε ^ 2)) atTop (𝓝 0) := by
      have h1 := ENNReal.tendsto_ofReal tendsto_one_div_atTop_nhds_zero_nat
      rw [ENNReal.ofReal_zero] at h1
      have h2 := ENNReal.Tendsto.div_const h1 (b := ENNReal.ofReal (ε ^ 2))
        (Or.inr (ENNReal.ofReal_pos.2 (by positivity)).ne')
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hms : Measurable (fun w => ENNReal.ofReal ((Ym m w - Y w) ^ 2)) :=
      (((measurable_Ym m).sub measurable_Y).pow_const 2).ennreal_ofReal
    refine le_trans (measure_mono fun w hw => ?_) ((meas_ge_le_lintegral_div hms.aemeasurable
      (ENNReal.ofReal_pos.2 (by positivity : 0 < ε ^ 2)).ne' ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_div_right (close_L2 hm) _))
    refine ENNReal.ofReal_le_ofReal ?_
    have hw' : ε ≤ |Ym m w - Y w| := hw
    rw [← sq_abs (Ym m w - Y w)]
    exact pow_le_pow_left₀ hε.le hw' 2
  have h1 := (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hdis.tendsto) t
  have h2 : Tendsto (fun m => charFun (gaussianReal 0 (∫ w, Ym m w ^ 2 ∂wiener).toNNReal) t) atTop
      (𝓝 (charFun (gaussianReal 0 (1 / 3)) t)) := by
    refine char_tendsto ?_ t
    refine (var_tendsto.congr fun m => ?_).trans (by simp)
    rw [Real.coe_toNNReal _ (integral_nonneg fun _ => sq_nonneg _)]
  refine tendsto_nhds_unique h1 (h2.congr fun m => ?_)
  rw [← (law_Ym m).map_eq]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- `E(S_n²) = n`. -/
lemma var_sum (hX : ∀ i, MemLp (X i) 2 P) (hi : iIndepFun X P) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0)
    (h2 : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1) (n : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range n, X i ω) ^ 2 ∂P = n := by
  have h := IndepFun.variance_sum (s := Finset.range n) (fun j _ => hX j)
    fun i _ j _ hij => hi.indepFun hij
  have hS : AEMeasurable (∑ i ∈ Finset.range n, X i) P :=
    (memLp_finsetSum' _ fun j _ => hX j).aestronglyMeasurable.aemeasurable
  have hz : ∫ ω, (∑ i ∈ Finset.range n, X i) ω ∂P = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun j _ => (hX j).integrable one_le_two]
    simp [h0]
  rw [variance_of_integral_eq_zero hS hz, Finset.sum_congr rfl fun i _ =>
    (variance_of_integral_eq_zero (hX i).aestronglyMeasurable.aemeasurable (h0 i)).trans (h2 i)] at h
  simpa using h

/-- `x.prob.donsker.area.solution`: `(S_1 + ⋯ + S_n) / n^{3/2}` converges in distribution to a
normal variable with mean `0` and variance `1/3`. -/
theorem area_limit (hX : ∀ i, AEMeasurable (X i) P) (hi : iIndepFun X P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) (h0 : ∫ ω, X 0 ω ∂P = 0)
    (h2 : ∫ ω, X 0 ω ^ 2 ∂P = 1) :
    TendstoInDistribution (fun (n : ℕ) ω =>
        (∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (k + 1), X i ω) / (n : ℝ) ^ (3 / 2 : ℝ))
      atTop id (fun _ => P) (gaussianReal 0 (1 / 3)) := by
  have hsq : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1 := fun i =>
    ((hd i).comp (measurable_id.pow_const 2)).integral_eq.trans h2
  have hz : ∀ i, ∫ ω, X i ω ∂P = 0 := fun i => (hd i).integral_eq.trans h0
  have hL : ∀ i, MemLp (X i) 2 P := fun i => by
    refine (memLp_two_iff_integrable_sq (hX i).aestronglyMeasurable).2 ?_
    by_contra h
    have := hsq i
    rw [integral_undef h] at this
    exact zero_ne_one this
  have hdis := donsker_distribution hX hi hd h0 h2 brownian_wiener
    (fun w => w.continuous) continuous_area.measurable (ae_of_all _ fun _ => continuous_area.continuousAt)
  let A : ℕ → Ω → ℝ := fun n ω => area (rescaled n fun i => X i ω)
  let R : ℕ → Ω → ℝ := fun n ω => (∑ i ∈ Finset.range n, X i ω) / (2 * (n * √n))
  have hAm : ∀ n, AEMeasurable (A n) P := hdis.forall_aemeasurable
  have hSL : ∀ n, MemLp (fun ω => ∑ i ∈ Finset.range n, X i ω) 2 P := fun n =>
    memLp_finsetSum _ fun j _ => hL j
  have hRL : ∀ n, MemLp (R n) 2 P := fun n => (hSL n).mul_const _
  -- `E(R_n²) = 1/(4n²)`
  have hR2 : ∀ n : ℕ, 0 < n → ∫ ω, R n ω ^ 2 ∂P = 1 / (4 * n ^ 2) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hqq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
    simp only [R, div_pow]
    rw [integral_div, var_sum hL hi hz hsq n, mul_pow, mul_pow, hqq]
    field_simp
    norm_num
  have hR1 : ∀ n : ℕ, 0 < n → ∫ ω, |R n ω| ∂P ≤ 1 / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ∫ ω, |R n ω| ∂P ≤ ∫ ω, (n * R n ω ^ 2 + 1 / (4 * n)) ∂P := by
      refine integral_mono ((hRL n).integrable one_le_two).abs
        (((hRL n).integrable_sq.const_mul _).add (integrable_const _)) fun ω => ?_
      change |R n ω| ≤ n * R n ω ^ 2 + 1 / (4 * n)
      have h3 : n * R n ω ^ 2 + 1 / (4 * n) - |R n ω| = (n : ℝ)⁻¹ * (n * |R n ω| - 1 / 2) ^ 2 := by
        rw [← sq_abs (R n ω)]; field_simp; ring
      have : 0 ≤ (n : ℝ)⁻¹ * (n * |R n ω| - 1 / 2) ^ 2 := by positivity
      linarith
    rw [integral_add ((hRL n).integrable_sq.const_mul _) (integrable_const _), integral_const_mul,
      hR2 n hn, integral_const, probReal_univ, one_smul] at h1
    refine h1.trans ?_
    have : (n : ℝ) * (1 / (4 * n ^ 2)) + 1 / (4 * n) = (1 / 2) * (1 / n) := by field_simp; norm_num
    rw [this]
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  let Q : ℕ → Ω → ℝ := fun n ω =>
    (∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (k + 1), X i ω) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hQm : ∀ n, AEMeasurable (Q n) P := fun n => by
    have h3 : ∀ k, AEMeasurable (fun ω => ∑ i ∈ Finset.range (k + 1), X i ω) P := fun k =>
      (hSL (k + 1)).aestronglyMeasurable.aemeasurable
    exact (Finset.aemeasurable_fun_sum _ fun k _ => h3 k).div_const _
  have hQ : ∀ n : ℕ, 0 < n → ∀ ω, Q n ω = A n ω + R n ω := fun n hn ω =>
    sum_eq hn (s := fun k => ∑ i ∈ Finset.range k, X i ω) (by simp)
  refine ⟨hQm, aemeasurable_id, ?_⟩
  have hlaw : (wiener.map fun w => area (restr (path (fun t (w : Traj) => w t)
      (fun w => w.continuous) w))) = gaussianReal 0 (1 / 3) := by
    rw [← law_Y.map_eq]
    exact congrArg (fun f => wiener.map f) (funext area_restr)
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun g hgb hgL => ?_
  obtain ⟨L, hL'⟩ := hgL
  have hgm : Measurable g := hL'.continuous.measurable
  have hA := tendsto_iff_forall_lipschitz_integral_tendsto.1 hdis.tendsto g hgb ⟨L, hL'⟩
  have hbd : ∃ K, ∀ x, ‖g x‖ ≤ K := by
    obtain ⟨C, hC⟩ := hgb
    refine ⟨C + ‖g 0‖, fun x => ?_⟩
    have h3 := hC x 0
    rw [dist_eq_norm] at h3
    linarith [norm_sub_norm_le (g x) (g 0)]
  obtain ⟨K, hK⟩ := hbd
  have hgi : ∀ {f : Ω → ℝ}, AEMeasurable f P → Integrable (fun ω => g (f ω)) P := fun hf =>
    Integrable.of_bound (hgm.comp_aemeasurable hf).aestronglyMeasurable K (ae_of_all _ fun _ => hK _)
  -- `|E(g(Φ(W_n) + R_n)) - E(g(Φ(W_n)))| ≤ L E|R_n|`
  have hdiff : Tendsto (fun n => ∫ ω, g (Q n ω) ∂P - ∫ ω, g (A n ω) ∂P) atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => (L : ℝ) * (1 / n)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (L : ℝ)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← integral_sub (hgi (hQm n)) (hgi (hAm n))]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h3 : ∫ ω, ‖g (Q n ω) - g (A n ω)‖ ∂P ≤ ∫ ω, L * |R n ω| ∂P := by
      refine integral_mono ((hgi (hQm n)).sub (hgi (hAm n))).norm
        (((hRL n).integrable one_le_two).abs.const_mul _) fun ω => ?_
      have h4 := hL'.dist_le_mul (Q n ω) (A n ω)
      rw [dist_eq_norm, Real.dist_eq, hQ n hn ω, add_sub_cancel_left] at h4
      change ‖g (Q n ω) - g (A n ω)‖ ≤ _
      rw [hQ n hn ω]
      exact h4
    rw [integral_const_mul] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left (hR1 n hn) L.2)
  have h5 := hdiff.add hA
  rw [zero_add] at h5
  have m1 : ∀ n, ∫ x, g x ∂(P.map (Q n)) = ∫ ω, g (Q n ω) ∂P := fun n =>
    integral_map (hQm n) hgm.aestronglyMeasurable
  have m2 : ∀ n, ∫ x, g x ∂(P.map (A n)) = ∫ ω, g (A n ω) ∂P := fun n =>
    integral_map (hAm n) hgm.aestronglyMeasurable
  have h6 : ∫ x, g x ∂((gaussianReal 0 (1 / 3)).map id) = ∫ x, g x ∂(wiener.map fun w =>
      area (restr (path (fun t (w : Traj) => w t) (fun w => w.continuous) w))) := by
    rw [Measure.map_id, hlaw]
  change Tendsto (fun n => ∫ x, g x ∂(P.map (Q n))) atTop
    (𝓝 (∫ x, g x ∂((gaussianReal 0 (1 / 3)).map id)))
  rw [h6]
  refine h5.congr fun n => ?_
  rw [m1 n]
  change _ - _ + ∫ x, g x ∂(P.map (A n)) = _
  rw [m2 n]
  ring

end Arche.Lessons.ProbDonsker.Area

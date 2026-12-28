import Arche.Lessons.Astra.NtExplicit1.Shared
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
namespace Arche.Lessons.Astra.NtExplicit1.Trivial
noncomputable section

open Set Filter Complex MeasureTheory
open scoped Topology Real

def density (u : ℝ) : ℝ := 1 / (u * (u ^ 2 - 1))
def J (x : ℝ) (s : ℂ) : ℂ := ∫ u in Ioi x, (density u : ℂ) * (u : ℂ) ^ (-s)
def tail (x : ℝ) := ∫ u in Ioi x, density u / Real.log u

private lemma bounds {u : ℝ} (hu : 2 ≤ u) : 0 ≤ density u ∧ density u ≤ u ^ (-2 : ℝ) := by
  have hp : 0 < u := by linarith
  have h : u ≤ u ^ 2 - 1 := by nlinarith
  unfold density
  rw [Real.rpow_neg hp.le, Real.rpow_two, ← one_div]
  exact ⟨div_nonneg zero_le_one (mul_nonneg hp.le (hp.le.trans h)),
    one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left h hp.le])⟩

private lemma meas : Measurable density := by unfold density; fun_prop

private lemma iden {x : ℝ} (hx : 2 ≤ x) : IntegrableOn density (Ioi x) := by
  refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
    (show 0 < x by linarith)).mono' meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  obtain ⟨hp, hb⟩ := bounds (hx.trans (le_of_lt hu))
  rwa [Real.norm_of_nonneg hp]

private lemma mell {x : ℝ} (hx : 2 ≤ x) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => (density u : ℂ) * (u : ℂ) ^ (-s)) (Ioi x) ∧
    DifferentiableAt ℂ (J x) s := by
  let g : ℝ → ℂ := (Ioi x).indicator fun u => (density u : ℂ)
  have hx0 : 0 < x := by linarith
  have pt (s : ℂ) : (fun u : ℝ => (u : ℂ) ^ (1 - s - 1) • g u) =
      (Ioi x).indicator fun u : ℝ => (density u : ℂ) * (u : ℂ) ^ (-s) := by
    funext u
    by_cases h : u ∈ Ioi x
    · simp [g, indicator_of_mem h, smul_eq_mul, show 1 - s - 1 = -s by ring, mul_comm]
    · simp [g, indicator_of_notMem h]
  have e (s : ℂ) : J x s = mellin g (1 - s) := by
    rw [mellin, pt, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hx0.le), J]
  have loc : LocallyIntegrableOn g (Ioi 0) := by
    have hi : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr
      (Integrable.ofReal (iden hx))
    exact hi.locallyIntegrable.locallyIntegrableOn _
  have top : g =O[atTop] (fun u : ℝ => u ^ (-(2 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_gt_atTop x] with u hu
    obtain ⟨hp,hb⟩ := bounds (hx.trans hu.le)
    simp only [g, indicator_of_mem (show u ∈ Ioi x from hu), one_mul, norm_real,
      Real.norm_of_nonneg hp]
    exact hb.trans (le_abs_self _)
  have bot : g =O[𝓝[>] 0] (fun u : ℝ => u ^ (-(-s.re))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx0)] with u hu
    have hn : u ∉ Ioi x := fun h => lt_asymm (show u < x from hu) h
    simp [g, indicator_of_notMem hn]
  have hh : (1 - s).re < 2 := by simp; linarith
  have hl : -s.re < (1 - s).re := by simp
  constructor
  · have h := mellinConvergent_of_isBigO_rpow loc top hh bot hl
    rw [MellinConvergent, pt] at h
    exact (h.mono_set (Ioi_subset_Ioi hx0.le)).congr_fun
      (fun u hu => indicator_of_mem hu _) measurableSet_Ioi
  · have hd := mellin_differentiableAt_of_isBigO_rpow loc top hh bot hl
    rw [show J x = fun s => mellin g (1 - s) from funext e]
    exact DifferentiableAt.comp (f := fun z : ℂ => 1 - z) s hd (by fun_prop)

theorem int {x : ℝ} (hx : 2 ≤ x) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => (density u : ℂ) * (u : ℂ) ^ (-s)) (Ioi x) :=
  (mell hx hs).1

theorem analytic {x : ℝ} (hx : 2 ≤ x) : AnalyticOnNhd ℂ (J x) {s | 0 < s.re} :=
  DifferentiableOn.analyticOnNhd (fun _ hs => (mell hx hs).2.differentiableWithinAt)
    (isOpen_lt continuous_const continuous_re)

private def kernel (y u : ℝ) : ℂ := (density u : ℂ) * (u : ℂ) ^ (-(y : ℂ))

private lemma joint {x : ℝ} (hx : 2 ≤ x) :
    Integrable (Function.uncurry kernel)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi x))) := by
  have he := integrableOn_exp_mul_Ioi
    (neg_neg_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))) 0
  refine (Integrable.mul_prod he (iden hx)).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    exact (meas.comp measurable_snd).complex_ofReal.mul
      (measurable_snd.complex_ofReal.pow measurable_fst.complex_ofReal.neg)
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)]
    with ⟨y,u⟩ ⟨hy,hu⟩
  have hu2 := hx.trans (le_of_lt hu)
  have hu0 : 0 < u := by linarith
  have hd := (bounds hu2).1
  simp only [Function.uncurry_apply_pair, kernel, norm_mul, norm_real, Real.norm_of_nonneg hd,
    norm_cpow_eq_rpow_re_of_pos hu0, neg_re, ofReal_re, Real.rpow_def_of_pos hu0]
  rw [mul_comm (density u), mul_neg, ← neg_mul]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (Real.log_le_log (by norm_num) hu2)) (le_of_lt hy))) hd

theorem integrable {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun y : ℝ => J x y) (Ioi 0) := (joint hx).integral_prod_left

private lemma evaluate {u : ℝ} (hu : 1 < u) :
    (∫ y in Ioi (0 : ℝ), kernel y u) = ((density u / Real.log u : ℝ) : ℂ) := by
  have h : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans hu).ne'
  simp only [kernel, cpow_def_of_ne_zero h, mul_neg, ← neg_mul,
    ← ofReal_log (zero_lt_one.trans hu).le]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (by simpa using Real.log_pos hu)]
  simp [div_eq_mul_inv]

theorem formula {x : ℝ} (hx : 2 ≤ x) :
    (∫ y in Ioi (0 : ℝ), J x y) = (tail x : ℂ) := by
  refine (integral_integral_swap (joint hx)).trans ?_
  rw [tail, ← integral_complex_ofReal]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu =>
    evaluate ((show 1 < x by linarith).trans hu)

lemma itail {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun u => density u / Real.log u) (Ioi x) := by
  refine (Integrable.div_const (iden hx) (Real.log 2)).mono' ?_ ?_
  · exact (meas.div Real.measurable_log).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu2 := hx.trans (le_of_lt hu)
  have hd := (bounds hu2).1
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hh := Real.log_le_log (by norm_num) hu2
  rw [Real.norm_of_nonneg (div_nonneg hd (hl.le.trans hh))]
  exact div_le_div_of_nonneg_left hd hl hh

theorem bounded : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |tail x| ≤ C := by
  refine ⟨∫ u in Ioi (2 : ℝ), ‖density u / Real.log u‖, fun x hx => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set (itail le_rfl).norm (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall (Ioi_subset_Ioi hx)))

end
end Arche.Lessons.Astra.NtExplicit1.Trivial

import Arche.Lessons.Astra.ProbLine1.Laws

open MeasureTheory ProbabilityTheory Set Filter Topology Real

namespace Arche.Lessons.Astra.ProbLine1.Tails
open Shared
noncomputable section

local instance chiProb (k : ℕ) : IsProbabilityMeasure (chi k) := by
  unfold chi
  exact Measure.isProbabilityMeasure_map (by fun_prop)

local instance studentProb (k : ℕ) : IsProbabilityMeasure (student k) := by
  unfold student
  exact Measure.isProbabilityMeasure_map (by fun_prop)

/-- Normal central probability at the given squared scale. -/
def G (c q : ℝ) := (gaussianReal 0 1).real {z | |z| ≤ c * √q}
private def F (x : ℝ) := ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t
private lemma pdf_cont : Continuous (gaussianPDFReal 0 1) := by
  unfold gaussianPDFReal
  fun_prop

private lemma dF (x : ℝ) : HasDerivAt F (gaussianPDFReal 0 1 x) x :=
  intervalIntegral.integral_hasDerivAt_right (pdf_cont.intervalIntegrable _ _)
    pdf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter pdf_cont.continuousAt

variable {c : ℝ}

private lemma formula (hc : 0 < c) : G c = fun q => F (c * √q) - F (-(c * √q)) := by
  funext q
  have he : {z : ℝ | |z| ≤ c * √q} = Icc (-(c * √q)) (c * √q) :=
    Set.ext fun _ => abs_le
  have hh : -(c * √q) ≤ c * √q := neg_le_self (by positivity)
  rw [G, he, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _)),
    F, F, intervalIntegral.integral_interval_sub_left
      (pdf_cont.intervalIntegrable _ _) (pdf_cont.intervalIntegrable _ _),
    intervalIntegral.integral_of_le hh, integral_Icc_eq_integral_Ioc]

lemma continuous_G (hc : 0 < c) : Continuous (G c) := by
  have h : Continuous F := continuous_iff_continuousAt.mpr fun x => (dF x).continuousAt
  rw [formula hc]
  fun_prop

lemma bound (c q : ℝ) : ‖G c q‖ ≤ 1 := by
  rw [G, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

def D (c q : ℝ) := c / √(2 * π * q) * exp (-(c^2 * q) / 2)

lemma derivative (hc : 0 < c) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (G c) (D c q) q := by
  have d := (Real.hasDerivAt_sqrt hq.ne').const_mul c
  rw [formula hc]
  convert ((dF _).comp q d).sub ((dF _).comp q d.neg) using 1
  simp only [D, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_sq, mul_pow,
    Real.sq_sqrt hq, Real.sqrt_mul (show 0 ≤ 2 * π by positivity)]
  ring

lemma decreasing (hc : 0 < c) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    D c v < D c u := by
  unfold D
  have hv := hu.trans huv
  exact mul_lt_mul_of_pos_of_nonneg'
    (div_lt_div_of_pos_left hc (by positivity) (Real.sqrt_lt_sqrt (by positivity)
      (mul_lt_mul_of_pos_left huv (by positivity))))
    (Real.exp_le_exp.mpr (by gcongr)) (by positivity) (by positivity)

/-- Strict supporting line at squared scale one, by the mean value theorem. -/
lemma tangent (hc : 0 < c) {q : ℝ} (hq : 0 ≤ q) (hne : q ≠ 1) :
    G c q < G c 1 + D c 1 * (q - 1) := by
  rcases hne.lt_or_gt with h | h
  · obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (G c) (D c) h (continuous_G hc).continuousOn
      (fun _ hy => derivative hc (hq.trans_lt hy.1))
    have r := decreasing hc (hq.trans_lt hx.1) hx.2
    rw [e, lt_div_iff₀ (sub_pos.mpr h)] at r
    linarith
  · obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope (G c) (D c) h (continuous_G hc).continuousOn
      (fun _ hy => derivative hc (zero_lt_one.trans hy.1))
    have r := decreasing hc zero_lt_one hx.1
    rw [e, div_lt_iff₀ (sub_pos.mpr h)] at r
    linarith

import Mathlib

open MeasureTheory Real Set Filter
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain1.Integrals

def kernel (p : ℝ × ℝ) := log (max p.1 p.2) ^ 2
def row (x : ℝ) := 2 * (x * log x) - 2*x + 2

private lemma inner {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    IntegrableOn (fun s => kernel (x,s)) (Ioc (0 : ℝ) 1) ∧
    (∫ s in Ioc (0 : ℝ) 1, kernel (x,s)) = row x := by
  obtain ⟨hx, hx1⟩ := hx
  have hc : Continuous (fun s => kernel (x,s)) :=
    ((continuous_const.max continuous_id).log (fun s => (lt_of_lt_of_le hx (le_max_left x s)).ne')).pow 2
  refine ⟨hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  rw [← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
      (hc.intervalIntegrable x 1)]
  have ha : EqOn (fun s => kernel (x,s)) (fun _ => log x ^ 2) (uIcc 0 x) := by
    rw [uIcc_of_le hx.le]
    intro s hs
    simp [kernel, max_eq_left hs.2]
  have hb : EqOn (fun s => kernel (x,s)) (fun s => log s ^ 2) (uIcc x 1) := by
    rw [uIcc_of_le hx1]
    intro s hs
    simp [kernel, max_eq_right hs.1]
  let F := fun s : ℝ => s * (log s ^ 2 - 2 * log s + 2)
  have hl : ContinuousOn log (Icc x 1) :=
    continuousOn_id.log (fun _ hs => (hx.trans_le hs.1).ne')
  have hf : ContinuousOn F (Icc x 1) := by
    unfold F
    exact continuousOn_id.mul (((hl.pow 2).sub (continuousOn_const.mul hl)).add continuousOn_const)
  have hd (s : ℝ) (hs : s ∈ Ioo x 1) : HasDerivAt F (log s ^ 2) s := by
    have hn := (hx.trans hs.1).ne'
    have h := hasDerivAt_log hn
    convert (hasDerivAt_id' s).mul (((h.pow 2).sub (h.const_mul 2)).add_const 2) using 1
    simp [Pi.pow_def, Pi.sub_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_congr ha, intervalIntegral.integral_const,
    intervalIntegral.integral_congr hb, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      hx1 hf hd ((hl.pow 2).intervalIntegrable_of_Icc hx1)]
  simp [row, F]
  ring

private lemma outer : (∫ x in Ioc (0 : ℝ) 1, row x) = 1/2 := by
  let F := fun s : ℝ => s * (s * log s) - 3/2 * s^2 + 2*s
  have hf : Continuous F := by unfold F; fun_prop
  have hc : Continuous row := by unfold row; fun_prop
  have hd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : HasDerivAt F (row s) s := by
    have hn := hs.1.ne'
    have h := hasDerivAt_id' s
    convert ((h.mul (h.mul (hasDerivAt_log hn))).sub ((h.pow 2).const_mul (3/2))).add
      (h.const_mul 2) using 1
    simp [row]
    field_simp
    ring
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hf.continuousOn hd
      (hc.intervalIntegrable 0 1)]
  norm_num [F]

theorem certificate :
    (∫ x in (0 : ℝ)..1, -log x) = 1 ∧
    (∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, log (max p.1 p.2) ^ 2) = 1/2 := by
  constructor
  · rw [intervalIntegral.integral_neg, integral_log_from_zero]
    norm_num
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  have he : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hi : Integrable kernel (μ.prod μ) := by
    have hm : Measurable kernel := by unfold kernel; fun_prop
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨he.mono (fun _ h => (inner h).1), ?_⟩
    have hc : Continuous row := by unfold row; fun_prop
    have hr : Integrable row μ := hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    apply hr.congr
    filter_upwards [he] with x hx
    rw [← (inner hx).2]
    simp [kernel, Real.norm_eq_abs, μ]
  change (∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, kernel p) = 1/2
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    integral_prod kernel hi]
  exact (integral_congr_ae (he.mono fun _ h => (inner h).2)).trans outer

end Arche.Lessons.Astra.ClaimsDevAnaEndsSingularHangingChain1.Integrals

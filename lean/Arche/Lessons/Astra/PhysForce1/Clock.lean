import Mathlib

open Set Filter MeasureTheory Topology
noncomputable section
namespace Arche.Lessons.Astra.PhysForce1.Clock

variable {m a b E : ℝ} {U : ℝ → ℝ}

def F (m a E : ℝ) (U : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ s in a..y, √(m/(2*(E-U s)))

/-- Simultaneous convergence of the two truncated endpoints. -/
theorem lim {f : ℝ → ℝ} (lt : a < b) (i : IntervalIntegrable f volume a b) :
    Tendsto (fun p : ℝ × ℝ => ∫ s in p.1..p.2, f s)
      (𝓝[(Icc a b) ×ˢ (Icc a b)] (a,b)) (𝓝 (∫ s in a..b, f s)) := by
  have hc : ContinuousOn (fun u => ∫ s in a..u, f s) (Icc a b) :=
    uIcc_of_le lt.le ▸ intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc
  have hi {u : ℝ} (hu : u ∈ Icc a b) : IntervalIntegrable f volume a u :=
    i.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hu))
  have h : ContinuousOn (fun p : ℝ × ℝ => ∫ s in p.1..p.2, f s) (Icc a b ×ˢ Icc a b) := by
    refine ((hc.comp (s := Icc a b ×ˢ Icc a b) continuous_snd.continuousOn (fun _ hp => hp.2)).sub
      (hc.comp (s := Icc a b ×ˢ Icc a b) continuous_fst.continuousOn (fun _ hp => hp.1))).congr ?_
    exact fun _ hp => (intervalIntegral.integral_interval_sub_left (hi hp.2) (hi hp.1)).symm
  exact h (a,b) ⟨left_mem_Icc.mpr lt.le, right_mem_Icc.mpr lt.le⟩

/-- The travel time is a continuous clock even at the two turning points.
Only its interior derivative is needed in the mean value theorem. -/
theorem clock (hm : 0 < m) (lt : a < b) (cu : ContDiff ℝ 2 U)
    (low : ∀ s ∈ Ioo a b, U s < E)
    (i : IntervalIntegrable (fun s => √(m/(2*(E-U s)))) volume a b) :
    ContinuousOn (F m a E U) (Icc a b) ∧ StrictMonoOn (F m a E U) (Icc a b) ∧
    ∀ {x v : ℝ → ℝ} {t : ℝ}, 0 < t → x 0 = a → (∀ r, HasDerivAt x (v r) r) →
      (∀ r ∈ Icc 0 t, x r ∈ Icc a b) → (∀ r ∈ Ioo 0 t, x r ∈ Ioo a b ∧ 0 < v r) →
      (∀ r, m/2 * v r ^ 2 + U (x r) = E) → F m a E U (x t) = t := by
  have hc : ContinuousOn (F m a E U) (Icc a b) :=
    uIcc_of_le lt.le ▸ intervalIntegral.continuousOn_primitive_interval' i left_mem_uIcc
  have hd (s : ℝ) (hs : s ∈ Ioo a b) :
      HasDerivAt (F m a E U) (√(m/(2*(E-U s)))) s := by
    have hu := cu.continuous
    have meas : Measurable (fun z => √(m/(2*(E-U z)))) := by fun_prop
    refine intervalIntegral.integral_hasDerivAt_right
      (i.mono_set (uIcc_subset_uIcc left_mem_uIcc
        (Icc_subset_uIcc (Ioo_subset_Icc_self hs)))) meas.aestronglyMeasurable.stronglyMeasurableAtFilter ?_
    exact (continuousAt_const.div (continuousAt_const.mul
      (continuousAt_const.sub hu.continuousAt))
      (mul_ne_zero (by norm_num) (sub_pos.mpr (low s hs)).ne')).sqrt
  refine ⟨hc, strictMonoOn_of_deriv_pos (convex_Icc a b) hc ?_, ?_⟩
  · rw [interior_Icc]
    intro s hs
    rw [(hd s hs).deriv]
    exact Real.sqrt_pos.mpr (div_pos hm (mul_pos (by norm_num) (sub_pos.mpr (low s hs))))
  intro x v t ht x0 dx ran inside energy
  have hcomp : ContinuousOn (F m a E U ∘ x) (Icc 0 t) :=
    hc.comp (fun r _ => (dx r).continuousAt.continuousWithinAt) ran
  have hrate (r : ℝ) (hr : r ∈ Ioo 0 t) : HasDerivAt (F m a E U ∘ x) 1 r := by
    obtain ⟨hrx, hv⟩ := inside r hr
    have eq : m/(2*(E-U (x r))) = (v r)⁻¹ ^ 2 := by
      rw [show 2*(E-U (x r)) = m*(v r)^2 by linarith [energy r]]
      field_simp
    have h := (hd _ hrx).comp r (dx r)
    rwa [eq, Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.mpr hv), inv_mul_cancel₀ hv.ne'] at h
  obtain ⟨r, hr, h⟩ := exists_hasDerivAt_eq_slope (F m a E U ∘ x) (fun _ => 1) ht hcomp hrate
  simp only [Function.comp_apply, x0, F, intervalIntegral.integral_same, sub_zero,
    eq_div_iff ht.ne', one_mul] at h
  exact h.symm

end Arche.Lessons.Astra.PhysForce1.Clock

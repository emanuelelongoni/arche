import Mathlib

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace Arche.Lessons.Astra.AnaDensityAnalysis3.Periods

theorem periods {E D : Set ℝ} (hE : MeasurableSet E) (hd : Dense D)
    (hp : ∀ t ∈ D, (fun x => x + t) '' E = E) :
    volume E = 0 ∨ volume Eᶜ = 0 := by
  let f := E.indicator (fun _ => (1 : ℝ))
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne).indicator hE
  have invariant (t : ℝ) (ht : t ∈ D) (x : ℝ) : f (x+t) = f x := by
    have e : x + t ∈ E ↔ x ∈ E := by
      conv_lhs => rw [← hp t ht]
      simp
    by_cases hx : x ∈ E
    · exact (indicator_of_mem (e.mpr hx) _).trans (indicator_of_mem hx (fun _ => (1 : ℝ))).symm
    · exact (indicator_of_notMem (mt e.mp hx) _).trans (indicator_of_notMem hx _).symm
  -- Use the continuous primitive to move both ends of a window at once.
  have windows (r x y : ℝ) :
      (∫ z in x-r..x+r, f z) = ∫ z in y-r..y+r, f z := by
    let W := fun t => ∫ z in (x-r)+t..(x+r)+t, f z
    have cp := intervalIntegral.continuous_primitive hi 0
    have cw : Continuous W := by
      have c := (cp.comp (continuous_const.add continuous_id :
        Continuous (fun t : ℝ => (x+r)+t))).sub (cp.comp (continuous_const.add continuous_id :
        Continuous (fun t : ℝ => (x-r)+t)))
      change Continuous (fun t => (∫ z in 0..(x+r)+t, f z) - ∫ z in 0..(x-r)+t, f z) at c
      simp_rw [intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)] at c
      exact c
    have eq : W = fun _ => ∫ z in x-r..x+r, f z := by
      apply hd.denseRange_subtypeVal.equalizer cw continuous_const
      funext t
      simp only [Function.comp_apply,W,← intervalIntegral.integral_comp_add_right,
        invariant t t.property]
    have e := congrFun eq (y-x)
    simpa only [W, show x-r+(y-x) = y-r by ring, show x+r+(y-x) = y+r by ring] using e.symm
  have mass (x r : ℝ) (hr : 0 < r) :
      volume (E ∩ closedBall x r) = ENNReal.ofReal (∫ z in x-r..x+r, f z) := by
    rw [Real.closedBall_eq_Icc, intervalIntegral.integral_of_le (by linarith),
      ← integral_Icc_eq_integral_Ioc, setIntegral_indicator hE, setIntegral_const,
      smul_eq_mul, mul_one, inter_comm]
    exact (ENNReal.ofReal_toReal
      (measure_mono inter_subset_left |>.trans_lt measure_Icc_lt_top).ne).symm
  by_contra! h
  have d := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hE
  obtain ⟨x,hx,lx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h.1 (ae_restrict_of_ae d)
  obtain ⟨y,hy,ly⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h.2 (ae_restrict_of_ae d)
  have e : (fun r => volume (E ∩ closedBall x r) / volume (closedBall x r)) =ᶠ[𝓝[>] 0]
      (fun r => volume (E ∩ closedBall y r) / volume (closedBall y r)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [mass x r hr, mass y r hr, windows r x y, Real.closedBall_eq_Icc,
      Real.closedBall_eq_Icc, Real.volume_Icc, Real.volume_Icc]
    ring_nf
  have eq := tendsto_nhds_unique (lx.congr' e) ly
  simp [hx, show y ∉ E from hy] at eq

end Arche.Lessons.Astra.AnaDensityAnalysis3.Periods

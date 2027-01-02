import Arche.Lessons.Astra.AnaFlux1.Shared

namespace Arche.Lessons.Astra.AnaFlux1.Mass
open Shared Real Set Filter Topology MeasureTheory
variable {ρ : ℝ → ℝ}

private lemma extend (hc : ContinuousOn ρ (Ici 0)) : Continuous (fun t => 4*π*t^2*ρ |t|) :=
  ((continuous_const.mul (continuous_id.pow 2)).mul
    (hc.comp_continuous continuous_abs (fun x => abs_nonneg x)))

private lemma agree {r : ℝ} (hr : 0 ≤ r) :
    mass ρ r = ∫ t in (0:ℝ)..r, 4*π*t^2*ρ |t| := by
  apply intervalIntegral.integral_congr_Ioo_of_le hr
  intro x hx
  simp only [abs_of_pos hx.1]

lemma derivative (hc : ContinuousOn ρ (Ici 0)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (mass ρ) (4*π*r^2*ρ r) r := by
  have hd := intervalIntegral.integral_hasDerivAt_right
    ((extend hc).intervalIntegrable (0:ℝ) r) ((extend hc).stronglyMeasurableAtFilter _ _)
    (extend hc).continuousAt
  rw [abs_of_pos hr] at hd
  exact hd.congr_of_eventuallyEq ((le_mem_nhds hr).mono fun _ hs => agree hs)

theorem diff (hc : ContinuousOn ρ (Ici 0)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (coeff ρ) ((4*π*ρ r - 3*coeff ρ r)/r) r := by
  have hd := (derivative hc hr).div ((hasDerivAt_id' r).pow 3) (pow_ne_zero 3 hr.ne')
  have he : coeff ρ =ᶠ[𝓝 r] fun x => mass ρ x / x^3 :=
    (eventually_ne_nhds hr.ne').mono fun x hx => ite_eq_right hx
  convert hd.congr_of_eventuallyEq he using 1
  rw [he.eq_of_nhds]
  norm_num
  field_simp

theorem cont (hc : ContinuousOn ρ (Ici 0)) : ContinuousOn (coeff ρ) (Ici 0) := by
  intro r hr
  rcases (show 0 ≤ r from hr).eq_or_lt with h|h
  · subst r
    apply continuousWithinAt_Ioi_iff_Ici.mp
    have pos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
    have hm : Tendsto (mass ρ) (𝓝[>] 0) (𝓝 0) := by
      have h0 := intervalIntegral.integral_hasDerivAt_right
        ((extend hc).intervalIntegrable (0:ℝ) 0) ((extend hc).stronglyMeasurableAtFilter _ _)
        (extend hc).continuousAt
      have ht := h0.continuousAt.continuousWithinAt (s := Ioi 0)
      unfold ContinuousWithinAt at ht
      simp only [intervalIntegral.integral_same] at ht
      exact ht.congr' (pos.mono fun _ hx => (agree hx.le).symm)
    have hg : Tendsto (fun x : ℝ => x^3) (𝓝[>] 0) (𝓝 0) := by
      simpa [Pi.pow_def] using (continuousWithinAt_id (x := (0:ℝ)) (s := Ioi 0)).pow 3 |>.tendsto
    have hd : Tendsto (fun x => 4*π*x^2*ρ x / (3*x^2)) (𝓝[>] 0) (𝓝 (coeff ρ 0)) := by
      have ht := (continuousWithinAt_Ioi_iff_Ici.mpr (hc 0 hr)).const_mul (4*π/3)
      simp only [coeff, ite_true]
      refine ht.tendsto.congr' (pos.mono fun x hx => ?_)
      field_simp
    have h' := HasDerivAt.lhopital_zero_nhdsGT (f' := fun x => 4*π*x^2*ρ x)
      (g' := fun x => 3*x^2) (pos.mono fun _ hx => derivative hc hx)
      (Eventually.of_forall fun x => by simpa [Pi.pow_def] using (hasDerivAt_id' x).pow 3)
      (pos.mono fun _ hx => by positivity) hm hg hd
    exact h'.congr' (pos.mono fun x hx => (ite_eq_right hx.ne').symm)
  · exact (diff hc h).continuousAt.continuousWithinAt

theorem zero {r R : ℝ} (h : ∀ s, 0 ≤ s → s < R → ρ s = 0) (hr : 0 ≤ r)
    (hlt : r < R) : mass ρ r = 0 := by
  unfold mass
  rw [intervalIntegral.integral_congr_Ioo_of_le (g := fun _ => (0:ℝ)) hr
    (fun x hx => by rw [h x hx.1.le (hx.2.trans hlt),mul_zero])]
  simp

theorem outside (hc : ContinuousOn ρ (Ici 0)) {r R : ℝ}
    (h : ∀ s, R < s → ρ s = 0) (hR : 0 ≤ R) (hr : R ≤ r) : mass ρ r = mass ρ R := by
  rw [agree (hR.trans hr), agree hR, ← intervalIntegral.integral_add_adjacent_intervals
    ((extend hc).intervalIntegrable 0 R) ((extend hc).intervalIntegrable R r),
    intervalIntegral.integral_congr_Ioo_of_le (f := fun t => 4*π*t^2*ρ |t|)
      (g := fun _ => (0:ℝ)) hr (fun x hx => by
        simp only [abs_of_pos (hR.trans_lt hx.1),h x hx.1,mul_zero])]
  simp

end Arche.Lessons.Astra.AnaFlux1.Mass

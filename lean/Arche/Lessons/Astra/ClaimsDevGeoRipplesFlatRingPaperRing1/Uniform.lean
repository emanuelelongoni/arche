import Arche.Lessons.Astra.ClaimsDevGeoRipplesFlatRingPaperRing1.Wire

open Filter MeasureTheory Set
open scoped Topology Interval

namespace Arche.Lessons.Astra.ClaimsDevGeoRipplesFlatRingPaperRing1.Uniform

noncomputable section

def unit : Set ℝ := Icc 0 1

private theorem integral_convergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℕ → ℝ → E} {g : ℝ → E}
    (hu : TendstoUniformlyOn f g atTop unit) (hc : ∀ n, ContinuousOn (f n) unit)
    (hg : ContinuousOn g unit) {t : ℝ} (ht : t ∈ unit) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..t, f n s) atTop (𝓝 (∫ s in (0 : ℝ)..t, g s)) := by
  have ht0 : 0 ≤ t := ht.1
  have sub : Icc (0 : ℝ) t ⊆ unit := fun _ h => ⟨h.1, h.2.trans ht.2⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε/2) (by linarith)] with n hn
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := t) (f := fun s => f n s - g s)
    (C := ε/2) (fun s hs => by
      rw [uIoc_of_le ht0] at hs
      have hh := hn s (sub ⟨hs.1.le, hs.2⟩)
      simpa only [dist_comm, dist_eq_norm] using hh.le)
  rw [intervalIntegral.integral_sub ((hc n).mono sub |>.intervalIntegrable_of_Icc ht0)
    ((hg.mono sub).intervalIntegrable_of_Icc ht0), sub_zero, abs_of_nonneg ht0] at hnorm
  have hub : (ε/2)*t ≤ ε/2 := mul_le_of_le_one_right (by positivity) ht.2
  exact (by rw [dist_eq_norm]; exact hnorm.trans_lt (hub.trans_lt (by linarith)))

private theorem speed_converges {v : ℕ → ℝ → ℂ} {δ : ℝ → ℂ}
    (h : TendstoUniformlyOn v δ atTop unit) :
    TendstoUniformlyOn (fun n x => ‖v n x‖) (fun x => ‖δ x‖) atTop unit := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε] with n hn x hx
  exact (abs_norm_sub_norm_le _ _).trans_lt (by simpa only [dist_eq_norm] using hn x hx)

theorem derivative_limit (f v : ℕ → ℝ → ℂ) (g δ : ℝ → ℂ)
    (hd : ∀ n t, t ∈ unit → HasDerivWithinAt (f n) (v n t) unit t)
    (hc : ∀ n, ContinuousOn (v n) unit)
    (hf : TendstoUniformlyOn f g atTop unit) (hv : TendstoUniformlyOn v δ atTop unit) :
    ContinuousOn δ unit ∧
    (∀ t ∈ unit, HasDerivWithinAt g (δ t) unit t) ∧
    Tendsto (fun n => ∫ s in (0 : ℝ)..1, ‖v n s‖) atTop (𝓝 (∫ s in (0 : ℝ)..1, ‖δ s‖)) := by
  have hδ := hv.continuousOn (Eventually.of_forall hc).frequently
  refine ⟨hδ, ?_, integral_convergence (speed_converges hv) (fun n => (hc n).norm) hδ.norm ⟨by norm_num, le_rfl⟩⟩
  intro t ht
  let ext (x : ℝ) := δ (projIcc 0 1 zero_le_one x)
  have he (x : ℝ) (hx : x ∈ unit) : ext x = δ x := by simp [ext, projIcc_of_mem zero_le_one hx]
  have hcont : Continuous ext := hδ.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) (fun _ => Subtype.property _)
  have heq (u : ℝ) (hu : u ∈ unit) : g 0 + (∫ y in (0 : ℝ)..u, ext y) = g u := by
    have hu0 : 0 ≤ u := hu.1
    have hs : Icc (0 : ℝ) u ⊆ unit := fun _ h => ⟨h.1, h.2.trans hu.2⟩
    have hFTC (n : ℕ) : f n 0 + (∫ y in (0 : ℝ)..u, v n y) = f n u := by
      have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu0
        ((fun x hx => (hd n x (hs hx)).continuousWithinAt.mono hs) : ContinuousOn (f n) (Icc 0 u))
        (fun x hx => (hd n x (hs (Ioo_subset_Icc_self hx))).hasDerivAt
          (Icc_mem_nhds hx.1 (hx.2.trans_le hu.2)))
        (((hc n).mono hs).intervalIntegrable_of_Icc hu0)
      rw [e, add_sub_cancel]
    have hleft := (hf.tendsto_at (show (0 : ℝ) ∈ unit from ⟨le_rfl, zero_le_one⟩)).add
      (integral_convergence hv hc hδ hu)
    have hright := hf.tendsto_at hu
    have e := tendsto_nhds_unique (hleft.congr' (Eventually.of_forall hFTC)) hright
    rw [← e]
    congr 1
    exact intervalIntegral.integral_congr (fun x hx => he x (hs (by rwa [uIcc_of_le hu0] at hx)))
  have hh := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hh' : HasDerivWithinAt (fun u => g 0 + (∫ y in (0 : ℝ)..u, ext y)) (δ t) unit t :=
    he t ht ▸ (hh.const_add (g 0)).hasDerivWithinAt
  exact hh'.congr (fun u hu => (heq u hu).symm) (heq t ht).symm

theorem lengths_converge :
    (∀ (f v : ℕ → ℝ → ℂ) (g δ : ℝ → ℂ),
      (∀ n t, t ∈ unit → HasDerivWithinAt (f n) (v n t) unit t) →
      (∀ n, ContinuousOn (v n) unit) →
      TendstoUniformlyOn f g atTop unit → TendstoUniformlyOn v δ atTop unit →
      ContinuousOn δ unit ∧
        (∀ t ∈ unit, HasDerivWithinAt g (δ t) unit t) ∧
        Tendsto (fun n => ∫ s in (0 : ℝ)..1, ‖v n s‖) atTop (𝓝 (∫ s in (0 : ℝ)..1, ‖δ s‖))) ∧
    (∃ f : ℕ → ℝ → ℂ, (∀ n, Differentiable ℝ (f n) ∧ Continuous (deriv (f n))) ∧
      TendstoUniformlyOn f (fun t => (Real.cos (2*Real.pi*t) : ℂ) +
        (Real.sin (2*Real.pi*t) : ℂ)*Complex.I) atTop unit ∧
      Tendsto (fun n => ∫ s in (0 : ℝ)..1, ‖deriv (f n) s‖) atTop (𝓝 (4*Real.pi))) := by
  refine ⟨derivative_limit, ?_⟩
  have he (t : ℝ) : Wire.circle t = (Real.cos (2*Real.pi*t) : ℂ) +
      (Real.sin (2*Real.pi*t) : ℂ)*Complex.I := by
    unfold Wire.circle Wire.K
    rw [show ((2 * Real.pi : ℝ) : ℂ)*Complex.I*(t : ℂ) =
        ((2 * Real.pi * t : ℝ) : ℂ)*Complex.I by push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simpa only [unit, Wire.length, show Wire.circle = _ from funext he] using Wire.longer_circles

end

end Arche.Lessons.Astra.ClaimsDevGeoRipplesFlatRingPaperRing1.Uniform

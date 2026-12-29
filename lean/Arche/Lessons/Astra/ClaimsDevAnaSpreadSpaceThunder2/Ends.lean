import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder2.Ends

open Filter MeasureTheory Metric
open scoped Topology

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev S := Metric.sphere (0 : E) 1

def line (c x : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  (∫ y in ball x (c*t), g y) / (2*c)

def space (c : ℝ) (x : E) (g : E → ℝ) (μ : Measure S) (t : ℝ) :=
  t * ∫ y : S, g (x + (c*t) • y.val) ∂μ

lemma doubled {u : ℝ → ℝ} {a : ℝ} (h : ∀ᶠ t in atTop, u t = a) :
    Tendsto (fun t => u (2*t) / u t) atTop (𝓝 (a/a)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [h,(tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually h]
    with t ht h2
  change u (2*t) = a at h2
  simp [ht,h2]

lemma inside {V : Type} [MetricSpace V] {c : ℝ} (hc : 0 < c) (x : V)
    {g : V → ℝ} (hs : HasCompactSupport g) :
    ∀ᶠ t : ℝ in atTop, ∀ y ∉ ball x (c*t), g y = 0 := by
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_ball x).mp hs.isCompact.isBounded
  filter_upwards [(tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop r)]
    with t ht y hy
  by_contra h
  exact hy (ball_subset_ball ht (hr (subset_closure (show y ∈ Function.support g from h))))

theorem long_after_line {c : ℝ} (hc : 0 < c) (x : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) (hs : HasCompactSupport g) (hn : ∀ y, 0 ≤ g y) (hp : ∃ y, 0 < g y) :
    0 < (∫ y, g y) / (2*c) ∧
    (∀ᶠ t in atTop, line c x g t = (∫ y, g y) / (2*c)) ∧
    Tendsto (fun t => line c x g (2*t) / line c x g t) atTop (𝓝 1) := by
  obtain ⟨y,hy⟩ := hp
  have ha : 0 < (∫ z, g z) / (2*c) :=
    div_pos (hg.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs hn hy.ne') (by positivity)
  have hh : ∀ᶠ t in atTop, line c x g t = (∫ z, g z) / (2*c) := by
    filter_upwards [inside hc x hs] with t ht
    rw [line,setIntegral_eq_integral_of_forall_compl_eq_zero ht]
  exact ⟨ha,hh,by simpa only [div_self ha.ne'] using doubled hh⟩

theorem long_after_space {c : ℝ} (hc : 0 < c) (x : E) {g : E → ℝ}
    (hs : HasCompactSupport g) (μ : Measure S) [IsProbabilityMeasure μ] :
    (∀ᶠ t in atTop, space c x g μ t = 0) ∧
    Tendsto (fun t => space c x g μ (2*t) / space c x g μ t) atTop (𝓝 0) := by
  have hh : ∀ᶠ t in atTop, space c x g μ t = 0 := by
    filter_upwards [inside hc x hs,eventually_ge_atTop 0] with t ht ht0
    have h (y : S) : g (x + (c*t) • y.val) = 0 := by
      apply ht
      have yn : ‖y.val‖ = 1 := by simp
      simp [mem_ball,dist_eq_norm,norm_smul,yn,abs_of_nonneg hc.le,abs_of_nonneg ht0]
    simp [space,h]
  exact ⟨hh,by simpa using doubled hh⟩

end Arche.Lessons.Astra.ClaimsDevAnaSpreadSpaceThunder2.Ends

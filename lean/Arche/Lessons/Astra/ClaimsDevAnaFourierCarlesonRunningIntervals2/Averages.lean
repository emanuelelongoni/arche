import Arche.Lessons.FourierPointwise.FejerLebesgue

open MeasureTheory Filter Topology
open scoped Real
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals2.Averages
open Arche.Lessons.FourierPointwise Shared

def g (x : ℝ) : ℂ := 2 + (Real.cos (2 * π * x) : ℂ)

open Classical in
def f (x : ℝ) : ℂ := if x ∈ Set.range ((↑) : ℚ → ℝ) then 5 else g x

lemma gc : Continuous g := by unfold g; fun_prop

lemma gp : Function.Periodic g 1 := by
  intro x
  unfold g
  rw [mul_add,mul_one,Real.cos_add_two_pi]

lemma same : f =ᵐ[volume] g := by
  have h : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ Set.range ((↑) : ℚ → ℝ) := by
    rw [ae_iff]
    simpa using! (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero (volume : Measure ℝ)
  filter_upwards [h] with x hx
  simp [f,hx]

lemma valid : Per f := by
  classical
  refine ⟨fun x => ?_, (gc.intervalIntegrable 0 1).congr_ae (ae_restrict_of_ae same.symm)⟩
  have iff : x + 1 ∈ Set.range ((↑) : ℚ → ℝ) ↔ x ∈ Set.range ((↑) : ℚ → ℝ) := by
    constructor
    · rintro ⟨q,hq⟩
      exact ⟨q-1,by push_cast; rw [hq]; ring⟩
    · rintro ⟨q,rfl⟩
      exact ⟨q+1,by push_cast; rfl⟩
  unfold f
  rw [gp x]
  exact if_congr iff rfl rfl

lemma equal (n : ℤ) : coeff f n = coeff g n := by
  unfold coeff
  apply intervalIntegral.integral_congr_ae
  filter_upwards [same] with x hx
  simp [hx]

lemma all_points (x : ℝ) : Tendsto (fun N => sigma f N x) atTop (𝓝 (g x)) := by
  have eq : sigma f = sigma g := by unfold sigma S; rw [show coeff f = coeff g from funext equal]
  rw [eq]
  apply FejerLebesgue.limit (per_cont gp gc)
  let p := fun t => ‖phi g x (g x) t‖
  have cp : Continuous p := by unfold p phi; have := gc; fun_prop
  have p0 : p 0 = 0 := by simp [p,phi,two_mul]
  have d := intervalIntegral.integral_hasDerivAt_right (cp.intervalIntegrable 0 0)
    (cp.stronglyMeasurableAtFilter volume _) cp.continuousAt
  rw [hasDerivAt_iff_tendsto_slope_zero,p0] at d
  simpa only [zero_add,intervalIntegral.integral_same,sub_zero,smul_eq_mul,one_div] using
    d.mono_left (nhdsGT_le_nhdsNE _)

theorem limits_of_averages : Per f ∧ (∀ n, coeff f n = coeff g n) ∧
    (f 0 = 5 ∧ f (1/2) = 5 ∧ f (1/4) = 5) ∧
    Tendsto (fun N => sigma f N 0) atTop (𝓝 3) ∧
    Tendsto (fun N => sigma f N (1/2)) atTop (𝓝 1) ∧
    Tendsto (fun N => sigma f N (1/4)) atTop (𝓝 2) := by
  have v (q : ℚ) : f q = 5 := by
    unfold f
    simp [show (q:ℝ) ∈ Set.range ((↑) : ℚ → ℝ) from ⟨q,rfl⟩]
  refine ⟨valid,equal,⟨by simpa using v 0, by simpa using v (1/2), by simpa using v (1/4)⟩,?_,?_,?_⟩
  · convert all_points 0 using 2
    norm_num [g]
  · convert all_points (1/2) using 2
    norm_num [g,show 2 * π * (1/2) = π by ring]
  · convert all_points (1/4) using 2
    norm_num [g,show 2 * π * (1/4) = π/2 by ring]

end Arche.Lessons.Astra.ClaimsDevAnaFourierCarlesonRunningIntervals2.Averages

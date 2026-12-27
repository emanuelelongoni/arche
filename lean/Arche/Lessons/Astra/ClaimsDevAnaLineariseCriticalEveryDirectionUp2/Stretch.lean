import Mathlib

open Set Metric Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaLineariseCriticalEveryDirectionUp2.Stretch

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Near (f : Plane → ℝ) := ∃ r : ℝ, 0 < r ∧ ∀ x : Plane, x ≠ 0 → ‖x‖ < r → 0 < f x
def Along (f : Plane → ℝ) (u : Plane) (r : ℝ) :=
  ∀ t : ℝ, 0 < t → t < r → 0 < f (t • u)

private theorem uniform (f : Plane → ℝ) (r : ℝ) (hr : 0 < r)
    (h : ∀ u ∈ sphere (0 : Plane) 1, Along f u r) : Near f := by
  refine ⟨r,hr,fun x hx hrx => ?_⟩
  have ht := norm_pos_iff.mpr hx
  have hu : ‖x‖⁻¹ • x ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ ht.ne']
  simpa [smul_inv_smul₀ ht.ne'] using h _ hu _ ht hrx

#check isCompact_sphere
#check Metric.sphere_nonempty
#check NormedSpace.sphere_nonempty
#check PiLp.continuous_apply
#check PiLp.continuous_toLp
#check PiLp.continuous_ofLp
#check PiLp.continuous_apply
#check PiLp.continuous_iff
#check Metric.eventually_nhds_iff
#check IsCompact.exists_isMinOn


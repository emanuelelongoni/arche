import Mathlib

namespace Arche.Lessons.Astra.PhysForce2.Pictures
open Real
noncomputable section

def F (u : ℝ) := -u
def y (t : ℝ) := 2 * sin t

theorem pictures :
    ContDiff ℝ 1 F ∧ (0 : ℝ) < π ∧
    (∀ t : ℝ, HasDerivAt sin (cos t) t ∧ HasDerivAt cos (F (sin t)) t) ∧
    (∀ t : ℝ, HasDerivAt y (2 * cos t) t ∧
      HasDerivAt (fun s => 2 * cos s) (F (y t)) t) ∧
    sin 0 = 0 ∧ y 0 = 0 ∧ sin π = 0 ∧ y π = 0 ∧
    sin (π/2) = 1 ∧ y (π/2) = 2 ∧ sin ≠ y := by
  refine ⟨by unfold F; fun_prop, pi_pos, fun t => ⟨hasDerivAt_sin t, hasDerivAt_cos t⟩,
    fun t => ⟨(hasDerivAt_sin t).const_mul 2, ?_⟩, sin_zero, by simp [y],
    sin_pi, by simp [y], sin_pi_div_two, by simp [y], ?_⟩
  · simpa [F,y] using (hasDerivAt_cos t).const_mul (2 : ℝ)
  · intro h
    have he := congrFun h (π/2)
    norm_num [y] at he

end
end Arche.Lessons.Astra.PhysForce2.Pictures

import Mathlib
import Arche.Developments.AroundTheLamp.Claim4

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesExactAroundTheLamp1.Examples
open Arche.Developments.AroundTheLamp.Claim4

noncomputable def wave (z : Plane) : ℝ := 150 * Real.sin (Complex.arg z.1)

theorem examples :
    Continuous (fun z : Plane => dir (z.1 ^ 2)) ∧
    Continuous (fun z : Plane => -dir z.1) ∧ Continuous wave ∧
    (∀ t : ℝ, dir ((pt t).1 ^ 2) = ((2*t : ℝ) : Directions)) ∧
    (∀ t : ℝ, -dir (pt t).1 = ((-t : ℝ) : Directions)) := by
  have h (n : ℕ) : Continuous (fun z : Plane => dir (z.1 ^ n)) := by
    have hc : Continuous (powDirection n).1 := (powDirection n).2
    exact hc.comp (continuous_id.subtype_mk (fun _ => trivial))
  refine ⟨h 2, ?_, ?_, ?_, ?_⟩
  · simpa using (h 1).neg
  · unfold wave
    simp only [Complex.sin_arg]
    exact continuous_const.mul ((Complex.continuous_im.comp continuous_subtypeVal).div
      continuous_subtypeVal.norm (fun z => norm_ne_zero_iff.mpr z.2))
  · intro t
    have hp : (pt t).1 = polar ‖(pt t).1‖ t := by
      change polar 1 t = polar ‖polar 1 t‖ t
      rw [norm_polar one_pos]
    simpa using dir_pow (z := pt t) hp 2
  · intro t
    change -dir (polar 1 t) = _
    rw [dir_polar one_pos, AddCircle.coe_neg]

end Arche.Lessons.Astra.ClaimsDevTopSheavesExactAroundTheLamp1.Examples

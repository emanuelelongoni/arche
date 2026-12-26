import Arche.Drills.Items.ThreePoints
namespace Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet2.Affine
open Arche.Drills.Items.ThreePoints
open Arche.Lessons.First.G1Affine.Group
open scoped _root_.Affine
noncomputable section

private def P : E := !₂[1, 1]
private def Q : E := !₂[3, 2]
private def R : E := !₂[9, 5]

theorem along_the_line :
    (∀ t : ℝ, R = P + t • (Q-P) ↔ t = 4) ∧
    ∀ f : E →ᵃ[ℝ] E, f P = 0 → f Q = !₂[2,5] → f R = !₂[8,20] := by
  have eq : R = P + (4 : ℝ) • (Q-P) := by
    ext i
    fin_cases i <;> norm_num [R, P, Q]
  constructor
  · intro t
    refine ⟨fun h => ?_, by rintro rfl; exact eq⟩
    have e := congrArg (fun x : E => x 1) h
    norm_num [R, P, Q] at e
    linarith
  · intro f h k
    have d : f.linear (Q - P) = f Q - f P := f.linear_apply_vsub Q P
    rw [eq, add_comm, ← vadd_eq_add, f.map_vadd, map_smul, d, h, k]
    ext i
    fin_cases i <;> norm_num

end
end Arche.Lessons.Astra.ClaimsDevGeoMotionsInvariantsRubberSheet2.Affine

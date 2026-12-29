import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoEightPathsFourWaysToI2.Changes

noncomputable section

def second (f : ℂ → ℂ) (z : ℂ) := f (z+1) - 2*f z + f (z-1)

theorem second_difference (z : ℂ) :
    second (fun w => w^2) z = 2 ∧
    second (fun w => 7*w+3) z = 0 ∧
    second (fun w => 5*w^2-4*w) z = 10 := by
  constructor
  · unfold second
    ring
  constructor <;> unfold second <;> ring

theorem one_step (U V W : ℂ → ℂ) (z : ℂ)
    (hu : U (z+1) = -U z) (hv : V (z+1) = W z) (hw : W (z+1) = V z) :
    (V (z+1) + W (z+1))/(U (z+1))^2 + (W (z+1) - U (z+1))/(V (z+1))^2 =
    (V z + W z)/(U z)^2 + (U z + V z)/(W z)^2 := by
  rw [hu, hv, hw, neg_sq, sub_neg_eq_add, add_comm (W z) (V z), add_comm (V z) (U z)]

end

end Arche.Lessons.Astra.ClaimsDevGeoEightPathsFourWaysToI2.Changes

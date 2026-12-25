import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m5` of `dev.ana.near.completion.the-horizon`, stated in the section
"Let the distances be the point".
-/

namespace Arche.Developments.TheHorizon.Claim5

variable {X : Type*} [MetricSpace X]

/-- The list of the distances from `x`, less those from `a`. -/
def f (a x y : X) : ℝ := dist x y - dist a y

/-- The claim `m5`. -/
theorem certificate (a : X) :
    -- the function lies between `-d(x,a)` and `d(x,a)`
    (∀ x y : X, |f a x y| ≤ dist x a) ∧
    -- the gaps are those of the distances themselves
    (∀ x x' y : X, f a x y - f a x' y = dist x y - dist x' y) ∧
    -- the largest gap is `d(x,x')`, and it is taken at `x'`
    (∀ x x' : X, |f a x x' - f a x' x'| = dist x x') ∧
    ∀ x x' : X, IsGreatest (Set.range fun y => |f a x y - f a x' y|) (dist x x') := by
  have gaps (x x' y : X) : f a x y - f a x' y = dist x y - dist x' y := sub_sub_sub_cancel_right _ _ _
  have top (x x' : X) : |f a x x' - f a x' x'| = dist x x' := by
    rw [gaps, dist_self, sub_zero, abs_of_nonneg dist_nonneg]
  refine ⟨fun x y => abs_dist_sub_le x a y, gaps, top, fun x x' => ⟨⟨x', top x x'⟩, ?_⟩⟩
  rintro _ ⟨y, rfl⟩
  change |f a x y - f a x' y| ≤ _
  rw [gaps]
  exact abs_dist_sub_le x x' y

end Arche.Developments.TheHorizon.Claim5

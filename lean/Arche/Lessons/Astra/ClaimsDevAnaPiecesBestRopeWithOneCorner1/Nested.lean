import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner1.Nested
noncomputable section

/-- The comparison needs only positivity and the larger Galerkin system.
Both solutions need not have been computed by the same basis. -/
theorem certificate {H : Type*} [AddCommGroup H] [Module ℝ H]
    (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (sym : ∀ x y, a x y = a y x)
    (pos : ∀ x, 0 ≤ a x x) (V W : Submodule ℝ H) (sub : V ≤ W)
    (u v w : H) (hv : v ∈ V) (hw : w ∈ W)
    (gal : ∀ z ∈ W, a w z = a u z) :
    a (u-w) (u-w) ≤ a (u-v) (u-v) := by
  have cross : a (u-w) (w-v) = 0 := by
    rw [map_sub a, LinearMap.sub_apply, gal _ (W.sub_mem hw (sub hv)), sub_self]
  have rev : a (w-v) (u-w) = 0 := (sym _ _).trans cross
  conv_rhs => rw [show u-v = u-w+(w-v) by abel]
  simp only [map_add,LinearMap.add_apply,cross,rev,zero_add,add_zero]
  exact le_add_of_nonneg_right (pos _)

end
end Arche.Lessons.Astra.ClaimsDevAnaPiecesBestRopeWithOneCorner1.Nested

import Mathlib.Topology.Instances.RealVectorSpace

set_option autoImplicit false

namespace Arche.Developments.AnyValues.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.bases.maps.any-values`, stated in the margin on
`f(π)` and on continuity.
-/

/-- The claim `m3`: a continuous map of the real numbers that respects sums is `x ↦ f(1) x`. -/
theorem certificate (f : ℝ → ℝ) (hc : Continuous f) (hf : ∀ x y, f (x + y) = f x + f y) :
    ∀ x, f x = f 1 * x := by
  intro x
  have h := map_real_smul (AddMonoidHom.mk' f hf) hc x 1
  simpa [mul_comm] using h

end Arche.Developments.AnyValues.Claim3

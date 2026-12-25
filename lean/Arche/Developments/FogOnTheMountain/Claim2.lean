import Arche.Developments.FogOnTheMountain.Basic

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.ana.linearise.partials.fog-on-the-mountain`, stated in the
section "Two walks and a landscape".
-/

namespace Arche.Developments.FogOnTheMountain.Claim2

/-- The claim `m2`. The derivative at a point of an open set `U` does not depend on the values
outside `U`, so `f` is taken on the whole plane. The partial derivatives are `D(1, 0)` and
`D(0, 1)`, and a linear map is known by what it does to a basis. -/
theorem certificate {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : ℝ × ℝ → W)
    (a b : ℝ) (D : ℝ × ℝ →L[ℝ] W) (hD : HasFDerivAt f D (a, b)) :
    -- both partial derivatives exist
    HasPartialX f a b (D (1, 0)) ∧ HasPartialY f a b (D (0, 1)) ∧
    -- and with them the formula holds
    ∀ p q : W, HasPartialX f a b p → HasPartialY f a b q →
      ∀ h k : ℝ, D (h, k) = h • p + k • q := by
  have hx : HasPartialX f a b (D (1, 0)) := hasPartialX_iff.mpr
    (hD.comp_hasDerivAt a ((hasDerivAt_id' a).prodMk (hasDerivAt_const a b)))
  have hy : HasPartialY f a b (D (0, 1)) := hasPartialY_iff.mpr
    (hD.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id' b)))
  refine ⟨hx, hy, fun p q hp hq h k => ?_⟩
  rw [hp.unique hx, hq.unique hy, ← map_smul, ← map_smul, ← map_add]
  simp

end Arche.Developments.FogOnTheMountain.Claim2

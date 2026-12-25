import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.ASpaceFromItsRing.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.points.functions.a-space-from-its-ring`, stated in the margin of "Not only
the points".
-/

/-- The claim `m5`. In the second part: if the same rational numbers `r` satisfy `r ≤ x` and `r ≤ y`, then `x = y`. -/
theorem certificate :
    (∀ x : ℝ, 0 ≤ x ↔ ∃ c : ℝ, x = c ^ 2) ∧
    ∀ x y : ℝ, {r : ℚ | (r : ℝ) ≤ x} = {r : ℚ | (r : ℝ) ≤ y} → x = y := by
  refine ⟨fun x => ⟨fun h => ⟨√x, (Real.sq_sqrt h).symm⟩, fun ⟨c, h⟩ => h ▸ sq_nonneg c⟩, fun x y h => ?_⟩
  have key : ∀ x y : ℝ, {r : ℚ | (r : ℝ) ≤ x} = {r : ℚ | (r : ℝ) ≤ y} → x ≤ y := by
    intro x y h
    by_contra c
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (not_le.1 c)
    have : r ∈ {r : ℚ | (r : ℝ) ≤ y} := h ▸ (h2.le : r ∈ {r : ℚ | (r : ℝ) ≤ x})
    exact absurd h1 (not_lt.2 this)
  exact le_antisymm (key x y h) (key y x h.symm)

end Arche.Developments.ASpaceFromItsRing.Claim5

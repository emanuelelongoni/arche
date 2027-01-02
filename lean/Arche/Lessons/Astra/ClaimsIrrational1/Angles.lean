import Mathlib

namespace Arche.Lessons.Astra.ClaimsIrrational1.Angles

open Real

theorem certificate (φ : ℝ) (ht : ∃ q : ℚ, φ = q * (2 * π))
    (hc : ∃ r : ℚ, cos φ = r) :
    cos φ ∈ ({-1, -1 / 2, 0, 1 / 2, 1} : Set ℝ) := by
  obtain ⟨q, rfl⟩ := ht
  exact niven ⟨q * 2, by push_cast; ring⟩ hc

end Arche.Lessons.Astra.ClaimsIrrational1.Angles

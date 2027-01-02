import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack2.Spokes

def shortest (α β : ℝ) : Prop :=
  (∃ k : ℤ, β = α - 360 / 12 * k) ∧
  ∀ k : ℤ, α - 360 / 12 * k ≠ β → |β| < |α - 360 / 12 * k|

theorem certificate : shortest 29 (-1) ∧ shortest 50 (-10) := by
  refine ⟨⟨⟨1, by norm_num⟩, ?_⟩, ⟨⟨2, by norm_num⟩, ?_⟩⟩
  · intro k h
    rcases lt_trichotomy k 1 with a|rfl|a
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
      rw [lt_abs]
      left
      norm_num
      linarith
    · norm_num at h
    · have : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      rw [lt_abs]
      right
      norm_num
      linarith
  · intro k h
    rcases lt_trichotomy k 2 with a|rfl|a
    · have : (k : ℝ) ≤ 1 := by exact_mod_cast (show k ≤ 1 by omega)
      rw [lt_abs]
      left
      norm_num
      linarith
    · norm_num at h
    · have : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
      rw [lt_abs]
      right
      norm_num
      linarith

end Arche.Lessons.Astra.ClaimsDevAnaOdeLogarithmWheelsThatTurnBack2.Spokes

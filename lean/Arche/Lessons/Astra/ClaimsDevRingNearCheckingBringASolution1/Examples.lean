import Mathlib.Tactic

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevRingNearCheckingBringASolution1.Examples

theorem m5 :
    (9 : ℚ) • ((0, 2/9) : ℚ × ℚ) - (8 : ℚ) • ((1/4, 0) : ℚ × ℚ) = (-2,2) ∧
    8 * (-2 : ℤ) + 9 * 2 = 2 ∧
    (1/2 : ℚ)^2 + 11 * (1/2 : ℚ)^2 = 3 ∧
    (4/3 : ℚ)^2 + 11 * (1/3 : ℚ)^2 = 3 ∧
    ¬ ∃ x y : ℤ, x^2 + 11*y^2 = 3 := by
  refine ⟨by ext <;> norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨x,y,h⟩
  have hy : y^2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  rw [hy] at h
  have : x ≤ -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x ≥ 2 := by omega
  rcases this with h'|h'|h'|h'|h' <;> nlinarith

end Arche.Lessons.Astra.ClaimsDevRingNearCheckingBringASolution1.Examples

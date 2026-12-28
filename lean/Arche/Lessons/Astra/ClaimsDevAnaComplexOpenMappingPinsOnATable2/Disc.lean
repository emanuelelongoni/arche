import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable2.Disc
theorem move :
    let φ := fun z : ℂ => (z - 1/2)/(1 - 1/2*z)
    (∀ z : ℂ, ‖z‖ ≤ 1 → 1 - 1/2*z ≠ 0) ∧
    φ (1/2) = 0 ∧ φ 1 = 1 ∧ φ (-1) = -1 ∧
    (1 - 1/2 : ℂ) = 1/2 ∧ (-1 - 1/2 : ℂ) = -3/2 ∧
    (1 - 1/2*(-1) : ℂ) = 3/2 := by
  refine ⟨?_, by norm_num⟩
  intro z hz he
  have e : z = 2 := by linear_combination -2 * he
  norm_num [e] at hz
end Arche.Lessons.Astra.ClaimsDevAnaComplexOpenMappingPinsOnATable2.Disc


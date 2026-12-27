import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet1.Square
theorem certificate : Continuous (fun x : ℝ => x^2) ∧
    Set.MapsTo (fun x : ℝ => x^2) (Set.Ioo 0 1) (Set.Ioo 0 1) ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) 1, x^2 ≠ x := by
  have lt (x : ℝ) (h : x ∈ Set.Ioo (0 : ℝ) 1) : x^2 < x := by
    rw [sq]
    exact mul_lt_of_lt_one_right h.1 h.2
  exact ⟨by fun_prop, fun x h => ⟨pow_pos h.1 _,(lt x h).trans h.2⟩,
    fun x h => (lt x h).ne⟩
end Arche.Lessons.Astra.ClaimsDevTopSimplicialBrouwerCrumpledSheet1.Square

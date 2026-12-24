import Mathlib
import Arche.Lessons.OrdinalSets.OmegaOne
namespace Arche.Lessons.OrdinalSets.Fodor
open Set OmegaOne

/-- logic.sets.fodor.proof. Diagonalise the clubs avoiding individual fibres. -/
theorem pressing {S : Set W} (h : Stationary S) (f : S → W) (r : ∀ a, f a < a.val) :
    ∃ b, Stationary {a | ∃ ha : a ∈ S, f ⟨a,ha⟩ = b} := by
  by_contra! bad
  unfold Stationary at bad
  push Not at bad
  choose C hc avoid using bad
  obtain ⟨a,ha,hd⟩ := h _ (diagonal C hc)
  let x : S := ⟨a,ha⟩
  exact Set.not_nonempty_iff_eq_empty.mpr (avoid (f x)) ⟨a, ⟨ha,rfl⟩, hd _ (r x)⟩
end Arche.Lessons.OrdinalSets.Fodor

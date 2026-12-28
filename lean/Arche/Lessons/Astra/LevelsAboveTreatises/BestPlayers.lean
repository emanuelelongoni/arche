import Arche.Lessons.Convex.Minimax

namespace Arche.Lessons.Astra.LevelsAboveTreatises.BestPlayers
open Matrix Arche.Lessons.Convex.Minimax

/-- The library's separation proof puts the positive orthant on the
column hull instead of subtracting it from the test point. It gives
both optimal mixtures and the two guarantees, including mixed replies. -/
theorem certificate {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (A : Matrix I J ℝ) :
    ∃ v : ℝ, IsGreatest (lo A '' P I) v ∧ IsLeast (hi A '' P J) v ∧
      ∃ p ∈ P I, ∃ q ∈ P J, (∀ z ∈ P J, v ≤ p ⬝ᵥ (A *ᵥ z)) ∧
        (∀ z ∈ P I, z ⬝ᵥ (A *ᵥ q) ≤ v) ∧ p ⬝ᵥ (A *ᵥ q) = v := by
  obtain ⟨v,left,right,p,hp,q,hq,lower,upper⟩ := bySeparation A
  exact ⟨v,left,right,p,hp,q,hq,lower,upper,le_antisymm (upper p hp) (lower q hq)⟩

end Arche.Lessons.Astra.LevelsAboveTreatises.BestPlayers

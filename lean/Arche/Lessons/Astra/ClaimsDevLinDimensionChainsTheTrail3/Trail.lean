import Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail3.Interval
import Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail3.Doubling

namespace Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail3.Trail
open Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail1.Dyadic

theorem certificate (K : Type*) [Field K] :
    (∀ (V : Type*) [AddCommGroup V] [Module K V],
      (∀ x : V, x + x = 0) ∨ Function.Bijective (fun x : V => x+x)) ∧
    (∀ n : ℕ, 1 ≤ n → IsEmpty (Module K (Fin n → ℤ))) ∧
    (∀ q : ℚ, (q : C) ∈ D ↔ ∃ n : ℕ, q.den = 2 ^ n) ∧
    hand 1 + hand 1 = 0 ∧ hand 2 + hand 2 ≠ 0 ∧ IsEmpty (Module K D) ∧
    Interval.Claim := by
  obtain ⟨a,b,c,d,e⟩ := Doubling.excluded K
  exact ⟨fun V _ _ => Doubling.twice K V, a,b,c,d,e,Interval.interval⟩
end Arche.Lessons.Astra.ClaimsDevLinDimensionChainsTheTrail3.Trail

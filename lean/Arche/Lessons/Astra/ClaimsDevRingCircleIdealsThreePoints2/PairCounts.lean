import Arche.Lessons.Next.N1Circle.Lengths

namespace Arche.Lessons.Astra.ClaimsDevRingCircleIdealsThreePoints2.PairCounts
open Arche.Lessons.Next.N1Circle Lengths

/-- Associates remove precisely constant units, multisets remove ordering.
The bijection records which two zeros belong to each linear factor. -/
theorem counts :
    (∀ g : Trig, IsUnit g ↔ ∃ r : ℝ, r ≠ 0 ∧ g = algebraMap ℝ Trig r) ∧
    (∀ g : Trig, Irreducible g ↔ deg g = 1) ∧
    ∀ f : Trig, f ≠ 0 → (∀ a ∈ zeros f, ‖a‖ = 1) → (zeros f).Nodup →
      Set.BijOn circlePairs (Factorisations f) (Pairings.Joinings (zeros f)) ∧
      ((zeros f).card = 2 → (Factorisations f).ncard = 1) ∧
      ((zeros f).card = 4 → (Factorisations f).ncard = 3) ∧
      ((zeros f).card = 6 → (Factorisations f).ncard = 15) := by
  refine ⟨Degree.unit_iff, Primes.irreducible_iff, ?_⟩
  intro f hf hc hs
  have circ_eq : circ (zeros f) = zeros f := Multiset.filter_eq_self.mpr hc
  have h := card_zeros hf
  have e := Lengths.count hf hc hs
  refine ⟨circ_eq ▸ Lengths.bijOn hf, ?_, ?_, ?_⟩
  · intro hn
    rw [e, show deg f = 1 by omega]
    decide
  · intro hn
    rw [e, show deg f = 2 by omega]
    decide
  · intro hn
    rw [e, show deg f = 3 by omega]
    decide

end Arche.Lessons.Astra.ClaimsDevRingCircleIdealsThreePoints2.PairCounts

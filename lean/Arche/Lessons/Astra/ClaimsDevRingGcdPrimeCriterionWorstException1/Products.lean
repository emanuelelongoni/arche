import Arche.Lessons.Next.N1Circle.Kaplansky

namespace Arche.Lessons.Astra.ClaimsDevRingGcdPrimeCriterionWorstException1.Products

open Arche.Lessons.Next.N1Circle.Kaplansky

/-- The submonoid of unit times finite prime products includes the empty product
of primes. Its divisor closure and Kaplansky's criterion follow together. -/
theorem m4 (R : Type*) [CommRing R] [IsDomain R] :
    (∀ a b : R, a * b ∈ primeProducts R → a ∈ primeProducts R ∧ b ∈ primeProducts R) ∧
    (UniqueFactorizationMonoid R ↔ ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → ∃ p ∈ P, Prime p) := by
  -- Cancel one prime at a time, ending with both factors units.
  refine ⟨fun _ _ h => step2 h, ?_⟩
  -- For the reverse implication, a missing nonzero element would generate
  -- an ideal avoiding the submonoid, hence lie in a prime ideal avoiding it.
  exact ⟨fun _ => step1, fun H => step4 fun _ ha => step3 H ha⟩

end Arche.Lessons.Astra.ClaimsDevRingGcdPrimeCriterionWorstException1.Products

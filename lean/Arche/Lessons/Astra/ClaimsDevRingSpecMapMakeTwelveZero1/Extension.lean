import Arche.Lessons.Rings.GaussianAxes
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero1.Extension
theorem certificate :
    (Ideal.span {(5 : ℤ)}).IsPrime ∧ ¬ (Ideal.span {(5 : GaussianInt)}).IsPrime := by
  constructor
  · exact Ideal.isPrime_span_singleton_of_prime (Nat.prime_iff_prime_int.mp Nat.prime_five)
  · rw [Ideal.span_singleton_prime (by decide : (5 : GaussianInt) ≠ 0)]
    change ¬ Prime ((5 : ℕ) : GaussianInt)
    rw [Arche.Gauss.castPrime]
    decide
end Arche.Lessons.Astra.ClaimsDevRingSpecMapMakeTwelveZero1.Extension

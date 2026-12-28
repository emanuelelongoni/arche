import Mathlib.RingTheory.Ideal.Prime
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Algebra.BigOperators.Associated

set_option autoImplicit false

namespace Arche.Developments.ThreeWays.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.circle.degree.three-ways`, stated in the boxes "Primes
cannot be split" and "Prime elements and prime ideals" and in the text between them.
-/

/-- In an integral domain every prime element is irreducible. An element `a ≠ 0` is prime if and only
if the ideal `(a)` of its multiples is a prime ideal. If a prime `p` divides a product of irreducible
elements `q₁, …, qₙ`, then some `qᵢ` is `p` times a unit. -/
theorem certificate (R : Type*) [CommRing R] [IsDomain R] :
    (∀ a : R, Prime a → Irreducible a) ∧
    (∀ a : R, a ≠ 0 → (Prime a ↔ (Ideal.span {a}).IsPrime)) ∧
    (∀ (p : R) (n : ℕ) (q : Fin n → R), Prime p → (∀ i, Irreducible (q i)) → p ∣ ∏ i, q i →
      ∃ i, ∃ w : R, IsUnit w ∧ q i = w * p) := by
  refine ⟨fun a h => h.irreducible, fun a h => (Ideal.span_singleton_prime h).symm,
    fun p n q hp hq h => ?_⟩
  obtain ⟨i, -, hi⟩ := hp.exists_mem_finset_dvd h
  obtain ⟨w, hw⟩ := hp.irreducible.associated_of_dvd (hq i) hi
  exact ⟨i, w, w.isUnit, by rw [← hw, mul_comm]⟩

end Arche.Developments.ThreeWays.Claim6

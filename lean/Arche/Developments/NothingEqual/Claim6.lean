import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.TypeTags.Basic

set_option autoImplicit false

namespace Arche.Developments.NothingEqual.Claim6

/-!
Certificate for the claim `m6` of `dev.alg.laws.free-unique.nothing-equal-without-reason`, stated
where one insertion in the free algebra decides about a law.

A semilattice is a `CommSemigroup` (an associative and commutative operation) in which `x * x = x`.
-/

/-- The claim `m6`. In a semilattice the second `x` may be left out. In the commutative monoid
`0, 1, 2, …` with addition, the choice `x = 1`, `y = z = 0` gives `2` on the left and `1` on the
right. -/
theorem certificate :
    (∀ (S : Type*) [CommSemigroup S], (∀ x : S, x * x = x) →
      ∀ x y z : S, (x * y) * (x * z) = x * (y * z)) ∧
    ∃ (M : Type) (_ : CommMonoid M) (x y z : M), (x * y) * (x * z) ≠ x * (y * z) := by
  refine ⟨fun S _ idem x y z => by rw [mul_mul_mul_comm, idem], ?_⟩
  exact ⟨Multiplicative ℕ, inferInstance, .ofAdd 1, .ofAdd 0, .ofAdd 0, by decide⟩

end Arche.Developments.NothingEqual.Claim6

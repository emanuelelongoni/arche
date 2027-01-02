import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

set_option autoImplicit false

namespace Arche.Developments.TwoKinds.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.content.inheritance.two-kinds`.

That an integral domain `R` has unique factorisation is `UniqueFactorizationMonoid R`.
`MvPolynomial σ R` is the ring of the polynomials over `R` in the letters `X i`, one for each `i` in
`σ`.
-/

open Polynomial

/-- The claim `m5`. -/
theorem certificate :
    -- unique factorisation passes to polynomials in one letter and in finitely many letters
    (∀ (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R],
      UniqueFactorizationMonoid R[X] ∧ UniqueFactorizationMonoid R[X][X] ∧
        ∀ (σ : Type*) [Finite σ], UniqueFactorizationMonoid (MvPolynomial σ R)) ∧
    -- the integers have unique factorisation, so the theorem holds for them
    (UniqueFactorizationMonoid ℤ ∧ UniqueFactorizationMonoid ℤ[X] ∧
      ∀ (σ : Type*) [Finite σ], UniqueFactorizationMonoid (MvPolynomial σ ℤ)) ∧
    -- every field has unique factorisation, so the theorem holds for it
    ∀ (K : Type*) [Field K], UniqueFactorizationMonoid K ∧ UniqueFactorizationMonoid K[X] ∧
      ∀ (σ : Type*) [Finite σ], UniqueFactorizationMonoid (MvPolynomial σ K) :=
  ⟨fun _ _ _ _ => ⟨inferInstance, inferInstance, fun _ _ => inferInstance⟩,
    ⟨inferInstance, inferInstance, fun _ _ => inferInstance⟩,
    fun _ _ => ⟨inferInstance, inferInstance, fun _ _ => inferInstance⟩⟩

end Arche.Developments.TwoKinds.Claim5

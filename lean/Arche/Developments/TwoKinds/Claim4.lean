import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoKinds.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.content.inheritance.two-kinds`.

That an integral domain `R` has unique factorisation is `UniqueFactorizationMonoid R`.
-/

open Polynomial

/-- An integer polynomial is primitive if no prime number divides all its coefficients. -/
def Primitive (f : ℤ[X]) : Prop := ∀ p : ℕ, p.Prime → ¬ ∀ n, (p : ℤ) ∣ f.coeff n

/-- `Primitive` agrees with the notion of Mathlib. -/
theorem primitive_iff (f : ℤ[X]) : Primitive f ↔ f.IsPrimitive := by
  constructor
  · intro h r hr
    by_contra hu
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (fun e => hu (Int.isUnit_iff_natAbs_eq.2 e))
    exact h p hp fun n =>
      (Int.natCast_dvd.2 hd).trans ((C_dvd_iff_dvd_coeff _ _).1 hr n)
  · intro hf p hp h
    exact (Nat.prime_iff_prime_int.1 hp).not_isUnit (hf p ((C_dvd_iff_dvd_coeff _ _).2 h))

/-- The claim `m4`. -/
theorem certificate :
    -- a prime element of an integral domain is prime as a constant
    (∀ (R : Type*) [CommRing R] [IsDomain R] (r : R), Prime r → Prime (C r : R[X])) ∧
    -- over a ring with unique factorisation every irreducible polynomial is prime
    (∀ (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (f : R[X]),
      Irreducible f → Prime f) ∧
    -- a primitive integer polynomial that is irreducible over the rational numbers is prime
    ∀ f : ℤ[X], Primitive f → Irreducible (f.map (Int.castRingHom ℚ)) → Prime f := by
  refine ⟨fun R _ _ r h => prime_C_iff.2 h, fun R _ _ _ f h => h.prime, fun f hf h => ?_⟩
  exact ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast ((primitive_iff f).1 hf)).2 h).prime

end Arche.Developments.TwoKinds.Claim4

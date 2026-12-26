import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoKinds.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.content.inheritance.two-kinds`.

`f.map (Int.castRingHom ℚ)` is the integer polynomial `f` as a polynomial with rational coefficients.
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

/-- The claim `m3`. -/
theorem certificate :
    -- the irreducible constants are the prime numbers and their negatives
    (∀ c : ℤ, Irreducible (C c : ℤ[X]) ↔ ∃ p : ℕ, p.Prime ∧ (c = p ∨ c = -p)) ∧
    -- a polynomial of positive degree is irreducible exactly when it is primitive and irreducible
    -- over the rational numbers
    ∀ f : ℤ[X], 0 < f.natDegree →
      (Irreducible f ↔ Primitive f ∧ Irreducible (f.map (Int.castRingHom ℚ))) := by
  refine ⟨fun c => ?_, fun f hf => ?_⟩
  · rw [UniqueFactorizationMonoid.irreducible_iff_prime, prime_C_iff, Int.prime_iff_natAbs_prime]
    constructor
    · exact fun h => ⟨_, h, Int.natAbs_eq c⟩
    · rintro ⟨p, hp, rfl | rfl⟩ <;> simpa using hp
  · rw [primitive_iff]
    constructor
    · intro h
      have hp := h.isPrimitive hf.ne'
      exact ⟨hp, (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).1 h⟩
    · rintro ⟨hp, h⟩
      exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp).2 h

end Arche.Developments.TwoKinds.Claim3

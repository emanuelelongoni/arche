import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatOddPrimesKnow.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.spec.touching.what-odd-primes-know`, stated in the section
"Closed sets are what equations describe". `PrimeSpectrum R` is the set of all prime ideals of `R`.
-/

variable {R : Type*} [CommRing R]

/-- The set of all elements that lie in every member of `A`. -/
def common (A : Set (PrimeSpectrum R)) : Set R := {x | ∀ Q ∈ A, x ∈ Q.asIdeal}

/-- `P` touches `A` if every element that lies in all members of `A` lies in `P`. -/
def Touches (P : PrimeSpectrum R) (A : Set (PrimeSpectrum R)) : Prop :=
  ∀ x ∈ common A, x ∈ P.asIdeal

/-- The set of the prime ideals that contain `E`. -/
def zeros (E : Set R) : Set (PrimeSpectrum R) := {P | ∀ x ∈ E, x ∈ P.asIdeal}

/-- The claim `m3`. -/
theorem certificate {R : Type*} [CommRing R] :
    -- a set of common zeros contains every prime ideal that touches it
    (∀ (E : Set R) (P : PrimeSpectrum R), Touches P (zeros E) → P ∈ zeros E) ∧
    -- a set that contains all prime ideals touching it is a set of common zeros
    (∀ A : Set (PrimeSpectrum R), (∀ P, Touches P A → P ∈ A) → A = zeros (common A)) := by
  refine ⟨fun E P h x hx => h x fun Q hQ => hQ x hx, fun A hA => ?_⟩
  exact Set.Subset.antisymm (fun P hP x hx => hx P hP) fun P hP => hA P hP

end Arche.Developments.WhatOddPrimesKnow.Claim3

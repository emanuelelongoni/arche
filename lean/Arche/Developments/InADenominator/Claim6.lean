import Arche.Lessons.First.W6Points.Fractions
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.InADenominator.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.points.fractions.in-a-denominator`, stated in the last paragraphs of
"One denominator, one equation". The third part is proved as on the page, with the ring of fractions.
-/

universe u

open Localization
open Arche.Lessons.First.W6Points Fractions

/-- The ring of fractions is the zero ring exactly if a power of `s` is `0`. -/
theorem zero_ring {R : Type*} [CommRing R] (s : R) :
    Subsingleton (Localization (Submonoid.powers s)) ↔ ∃ n : ℕ, s ^ n = 0 := by
  rw [← subsingleton_iff_zero_eq_one, eq_comm, ← mk_one, mk_eq_zero_iff]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, h⟩
    exact ⟨n, by simpa using h⟩
  · rintro ⟨n, h⟩
    exact ⟨s ^ n, ⟨n, rfl⟩, by simpa using h⟩

/-- An element that is zero at every place has a power that is `0`. -/
theorem power_zero {R : Type u} [CommRing R] (s : R)
    (h : ∀ (K : Type u) [Field K] (φ : R →+* K), φ s = 0) : ∃ n : ℕ, s ^ n = 0 := by
  by_contra hn
  rw [← zero_ring, not_subsingleton_iff_nontrivial] at hn
  -- a place of the ring of fractions
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (Localization (Submonoid.powers s))
  let _ : Field (Localization (Submonoid.powers s) ⧸ M) := Ideal.Quotient.field M
  let φ := (Ideal.Quotient.mk M).comp (algebraMap R (Localization (Submonoid.powers s)))
  have hs : IsUnit (φ s) := by
    have := (isUnit_den (⟨s, Submonoid.mem_powers s⟩ : Submonoid.powers s)).map (Ideal.Quotient.mk M)
    rwa [mk_one_eq_algebraMap] at this
  exact hs.ne_zero (h _ φ)

/-- The claim `m6`. -/
theorem certificate :
    (∀ (R : Type*) [CommRing R] (s : R),
      Subsingleton (Localization (Submonoid.powers s)) ↔ ∃ n : ℕ, s ^ n = 0) ∧
    (∀ (T : Type*) [CommRing T] (f : ZMod 4 →+* T) (X : T), f 2 * X = 1 → (1 : T) = 0) ∧
    ∀ (R : Type u) [CommRing R] (s : R),
      (∀ (K : Type u) [Field K] (φ : R →+* K), φ s = 0) → ∃ n : ℕ, s ^ n = 0 := by
  refine ⟨fun R _ s => zero_ring s, fun T _ f X h => ?_, fun R _ s => power_zero s⟩
  have h4 : f 2 * f 2 = 0 := by rw [← map_mul, show (2 : ZMod 4) * 2 = 0 by decide, map_zero]
  linear_combination X ^ 2 * h4 - (f 2 * X + 1) * h

end Arche.Developments.InADenominator.Claim6

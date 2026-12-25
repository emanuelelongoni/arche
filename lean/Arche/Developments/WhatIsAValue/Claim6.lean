import Arche.Lessons.Rings.PrimeIdeals
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas

set_option autoImplicit false

namespace Arche.Developments.WhatIsAValue.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.points.first.what-is-a-value`, stated in "Why not only the maximal ideals?".
-/

/-- The claim `m6`. -/
theorem certificate :
    (∀ (R S : Type*) [CommRing R] [CommRing S] (h : R →+* S) (Q : Ideal S),
      Q.IsPrime → (Q.comap h).IsPrime) ∧
    (∀ (R : Type*) [CommRing R] (a : R) (n : ℕ), 1 ≤ n → a ^ n = 0 →
      ∀ (K : Type*) [Field K] (φ : R →+* K), φ a = 0) ∧
    (∀ (R : Type*) [CommRing R] (a : R), (∀ P : Ideal R, P.IsPrime → a ∈ P) → ∃ n : ℕ, 1 ≤ n ∧ a ^ n = 0) ∧
    ((2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) * 2 = 0) ∧
    ((0 : ZMod 12) ≠ 6 ∧ ∀ P : Ideal (ZMod 12), P.IsPrime → 0 ∈ P ∧ 6 ∈ P) := by
  refine ⟨fun R S _ _ h Q hQ => PrimeIdeals.preimage h Q hQ, fun R _ a n hn ha K _ φ => ?_,
    fun R _ a ha => ?_, by decide, by decide, fun P hP => ⟨P.zero_mem, hP.mem_of_pow_mem 2 ?_⟩⟩
  · have : φ a ^ n = 0 := by rw [← map_pow, ha, map_zero]
    exact (pow_eq_zero_iff (by omega)).1 this
  · have : a ∈ nilradical R := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      exact fun {P} hP => ha P hP
    obtain ⟨n, hn⟩ := mem_nilradical.1 this
    exact ⟨n + 1, by omega, by rw [pow_succ, hn, zero_mul]⟩
  · rw [show (6 : ZMod 12) ^ 2 = 0 by decide]
    exact P.zero_mem

end Arche.Developments.WhatIsAValue.Claim6

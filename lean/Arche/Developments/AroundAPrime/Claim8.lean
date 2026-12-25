import Arche.Lessons.First.W6Points.Fractions
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.AroundAPrime.Claim8

/-!
Certificate for the claim `m8` of `dev.ring.points.near.around-a-prime`, the two integers in "Back from all points".
`Localization.mk a s` is the fraction `a/s`, and `Localization P.primeCompl` is `R_P`.
-/

open Localization
open Arche.Lessons.First.W6Points Fractions

/-- The multiples of a prime number form a prime ideal of `ℤ`. -/
theorem prime_span {p : ℕ} (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Int.natCast_ne_zero.2 hp.ne_zero)).2 (Nat.prime_iff_prime_int.1 hp)

/-- A prime number `q` other than `p` has an inverse in the localisation of `ℤ` at `(p)`. -/
theorem unit_near {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) (P : Ideal ℤ) [P.IsPrime]
    (hP : P = Ideal.span {(p : ℤ)}) : IsUnit (mk (q : ℤ) 1 : Localization P.primeCompl) := by
  have hs : (q : ℤ) ∈ P.primeCompl := by
    rw [Ideal.mem_primeCompl_iff, hP, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]
    exact fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hq).1 hd)
  exact isUnit_den (⟨q, hs⟩ : P.primeCompl)

/-- The claim `m8`, with the reason: `2` has an inverse near every `p ≠ 2`, and `3` near every `p ≠ 3`. -/
theorem certificate :
    (∀ p : ℕ, p.Prime → (Ideal.span {(p : ℤ)}).IsPrime ∧
      ∀ (P : Ideal ℤ) [P.IsPrime], P = Ideal.span {(p : ℤ)} →
        ((mk 2 1 : Localization P.primeCompl) ∣ mk 3 1 ∨ (mk 3 1 : Localization P.primeCompl) ∣ mk 2 1) ∧
        (p ≠ 2 → IsUnit (mk 2 1 : Localization P.primeCompl)) ∧
        (p ≠ 3 → IsUnit (mk 3 1 : Localization P.primeCompl))) ∧
    (¬ (2 : ℤ) ∣ 3 ∧ ¬ (3 : ℤ) ∣ 2) ∧
    ∀ (R : Type*) [CommRing R] (P : Ideal R) [P.IsPrime] (x : R),
      (mk x 1 : Localization P.primeCompl) = 0 → x ∈ P := by
  refine ⟨fun p hp => ⟨prime_span hp, fun P _ hP => ?_⟩, by decide, fun R _ P hP x h => ?_⟩
  · have two (h : p ≠ 2) : IsUnit (mk 2 1 : Localization P.primeCompl) := unit_near hp Nat.prime_two h P hP
    have three (h : p ≠ 3) : IsUnit (mk 3 1 : Localization P.primeCompl) := unit_near hp Nat.prime_three h P hP
    refine ⟨?_, two, three⟩
    by_cases h : p = 2
    · exact Or.inr (three (by omega)).dvd
    · exact Or.inl (two h).dvd
  · obtain ⟨u, hu, e⟩ := (mk_eq_zero_iff _ _).1 h
    exact (hP.mem_or_mem (e ▸ P.zero_mem : u * x ∈ P)).resolve_left hu

end Arche.Developments.AroundAPrime.Claim8

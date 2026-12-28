import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HiddenSix.Claim3

/-!
Certificate for the claim `m3` of `dev.ring.content.descend.hidden-six`, stated in "Gauss's lemma".
-/

open Polynomial

/-- An integer polynomial is primitive exactly when no prime number divides all its coefficients. -/
theorem primitive_iff (f : ℤ[X]) :
    f.IsPrimitive ↔ ∀ p : ℕ, p.Prime → ¬ ∀ n, (p : ℤ) ∣ f.coeff n := by
  constructor
  · intro hf p hp h
    exact (Nat.prime_iff_prime_int.1 hp).not_isUnit (hf p ((C_dvd_iff_dvd_coeff _ _).2 h))
  · intro h r hr
    by_contra hu
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (fun e => hu (Int.isUnit_iff_natAbs_eq.2 e))
    exact h p hp fun n =>
      (Int.natCast_dvd.2 hd).trans ((C_dvd_iff_dvd_coeff _ _).1 hr n)

/-- If no prime number divides all coefficients of the integer polynomial `g`, and none divides all
coefficients of `h`, then none divides all coefficients of `g h`. The second part says it for one
prime alone: if it divides all coefficients of the product, it divides all those of a factor. -/
theorem certificate :
    (∀ g h : ℤ[X], (∀ p : ℕ, p.Prime → ¬ ∀ n, (p : ℤ) ∣ g.coeff n) →
      (∀ p : ℕ, p.Prime → ¬ ∀ n, (p : ℤ) ∣ h.coeff n) →
      ∀ p : ℕ, p.Prime → ¬ ∀ n, (p : ℤ) ∣ (g * h).coeff n) ∧
    ∀ (g h : ℤ[X]) (p : ℕ), p.Prime → (∀ n, (p : ℤ) ∣ (g * h).coeff n) →
      (∀ n, (p : ℤ) ∣ g.coeff n) ∨ ∀ n, (p : ℤ) ∣ h.coeff n := by
  constructor
  · intro g h hg hh
    exact (primitive_iff _).1 (((primitive_iff g).2 hg).mul ((primitive_iff h).2 hh))
  · intro g h p hp
    simp only [← C_dvd_iff_dvd_coeff]
    exact (prime_C_iff.2 (Nat.prime_iff_prime_int.1 hp)).dvd_or_dvd

end Arche.Developments.HiddenSix.Claim3

import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatWasDropped.Claim7

/-!
Certificate for the claim `m7` of `dev.ana.deriv.newton.what-was-dropped`, stated in the problem
"Twice as many digits" and in the last problem of the section "Three proofs from one line".
-/

open Polynomial

/-- For `h` divisible by `p` the slope does not change modulo `p`. -/
theorem slope {f : ℤ[X]} {p c h : ℤ} (hh : p ∣ h) :
    f.derivative.eval (c + h) ≡ f.derivative.eval c [ZMOD p] := by
  refine (Int.modEq_iff_dvd.2 ?_).symm
  have := f.derivative.sub_dvd_eval_sub (c + h) c
  rw [add_sub_cancel_left] at this
  exact hh.trans this

/-- One can divide by a number that `p` does not divide. -/
theorem exists_inverse {p : ℕ} (hp : p.Prime) {d : ℤ} (hd : ¬ (p : ℤ) ∣ d) (m : ℕ) :
    ∃ u : ℤ, u * d ≡ 1 [ZMOD p ^ m] := by
  obtain ⟨u, v, h⟩ : IsCoprime d ((p : ℤ) ^ m) :=
    (((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 hd).symm).pow_right
  exact ⟨u, Int.modEq_iff_dvd.2 ⟨v, by linear_combination -h⟩⟩

/-- For `h` divisible by `p^n` the condition is a linear one, and `u` solves it. -/
theorem condition {f : ℤ[X]} {q c h u : ℤ} (hh : q ∣ h)
    (hu : u * f.derivative.eval c ≡ 1 [ZMOD q ^ 2]) :
    (q ^ 2 ∣ f.eval (c + h) ↔ f.derivative.eval c * h ≡ -f.eval c [ZMOD q ^ 2]) ∧
    (f.derivative.eval c * h ≡ -f.eval c [ZMOD q ^ 2] ↔ h ≡ -(u * f.eval c) [ZMOD q ^ 2]) := by
  obtain ⟨r, hr⟩ := f.binom_expansion c h
  constructor
  · have h2 : q ^ 2 ∣ r * h ^ 2 := (pow_dvd_pow_of_dvd hh 2).mul_left r
    rw [hr, dvd_add_left h2, Int.modEq_comm, Int.modEq_iff_dvd, sub_neg_eq_add, add_comm]
  · constructor
    · intro e
      calc h = 1 * h := (one_mul h).symm
        _ ≡ u * f.derivative.eval c * h [ZMOD q ^ 2] := (hu.symm.mul_right h)
        _ = u * (f.derivative.eval c * h) := by ring
        _ ≡ u * -f.eval c [ZMOD q ^ 2] := e.mul_left u
        _ = -(u * f.eval c) := by ring
    · intro e
      calc f.derivative.eval c * h ≡ f.derivative.eval c * -(u * f.eval c) [ZMOD q ^ 2] :=
            e.mul_left _
        _ = u * f.derivative.eval c * -f.eval c := by ring
        _ ≡ 1 * -f.eval c [ZMOD q ^ 2] := hu.mul_right _
        _ = -f.eval c := one_mul _

/-- The claim `m7`. It holds for `n = 0` too, where it says nothing. -/
theorem certificate (f : ℤ[X]) (p : ℕ) (hp : p.Prime) (n : ℕ) (c : ℤ)
    (hc : (p : ℤ) ^ n ∣ f.eval c) (hd : ¬ (p : ℤ) ∣ f.derivative.eval c) :
    -- there is a number that does the work of `1/f'(c)`
    (∃ u : ℤ, u * f.derivative.eval c ≡ 1 [ZMOD p ^ (2 * n)]) ∧
    -- and every such `u` gives an `h` as wanted
    (∀ u : ℤ, u * f.derivative.eval c ≡ 1 [ZMOD p ^ (2 * n)] →
      (p : ℤ) ^ n ∣ -(u * f.eval c) ∧ (p : ℤ) ^ (2 * n) ∣ f.eval (c + -(u * f.eval c)) ∧
      -- which is the only one modulo `p^(2n)`
      ∀ h : ℤ, (p : ℤ) ^ n ∣ h →
        ((p : ℤ) ^ (2 * n) ∣ f.eval (c + h) ↔ h ≡ -(u * f.eval c) [ZMOD p ^ (2 * n)])) ∧
    -- there is one, and any two are the same modulo `p^(2n)`
    (∃ h : ℤ, (p : ℤ) ^ n ∣ h ∧ (p : ℤ) ^ (2 * n) ∣ f.eval (c + h)) ∧
    (∀ h k : ℤ, (p : ℤ) ^ n ∣ h → (p : ℤ) ^ n ∣ k → (p : ℤ) ^ (2 * n) ∣ f.eval (c + h) →
      (p : ℤ) ^ (2 * n) ∣ f.eval (c + k) → h ≡ k [ZMOD p ^ (2 * n)]) ∧
    -- the slope stays the same modulo `p`, so the step can be repeated
    ∀ h : ℤ, (p : ℤ) ∣ h → f.derivative.eval (c + h) ≡ f.derivative.eval c [ZMOD p] ∧
      ¬ (p : ℤ) ∣ f.derivative.eval (c + h) := by
  have e : (p : ℤ) ^ (2 * n) = ((p : ℤ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm]
  have ex := exists_inverse hp hd (2 * n)
  have key (u : ℤ) (hu : u * f.derivative.eval c ≡ 1 [ZMOD p ^ (2 * n)]) (h : ℤ)
      (hh : (p : ℤ) ^ n ∣ h) :
      (p : ℤ) ^ (2 * n) ∣ f.eval (c + h) ↔ h ≡ -(u * f.eval c) [ZMOD p ^ (2 * n)] := by
    rw [e] at hu ⊢
    exact (condition hh hu).1.trans (condition hh hu).2
  have dv (u : ℤ) : (p : ℤ) ^ n ∣ -(u * f.eval c) := (hc.mul_left u).neg_right
  have every (u : ℤ) (hu : u * f.derivative.eval c ≡ 1 [ZMOD p ^ (2 * n)]) :
      (p : ℤ) ^ (2 * n) ∣ f.eval (c + -(u * f.eval c)) := (key u hu _ (dv u)).2 rfl
  obtain ⟨u, hu⟩ := ex
  refine ⟨⟨u, hu⟩, fun v hv => ⟨dv v, every v hv, key v hv⟩, ⟨_, dv u, every u hu⟩,
    fun h k h1 h2 h3 h4 => ((key u hu h h1).1 h3).trans ((key u hu k h2).1 h4).symm,
    fun h hh => ⟨slope hh, fun hk => hd ?_⟩⟩
  exact ((slope (f := f) (c := c) hh).dvd_iff).1 hk

end Arche.Developments.WhatWasDropped.Claim7

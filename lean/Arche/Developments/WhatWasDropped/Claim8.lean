import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatWasDropped.Claim8

/-!
Certificate for the claim `m8` of `dev.ana.deriv.newton.what-was-dropped`, stated in the section
"Near enough", before and after the box on simple roots.
-/

open Polynomial

/-- Two solutions modulo `p^n` that agree modulo `p` agree modulo `p^n`. -/
theorem same (f : ℤ[X]) {p : ℕ} (hp : p.Prime) (n : ℕ) (c h : ℤ) (hh : (p : ℤ) ∣ h)
    (hd : ¬ (p : ℤ) ∣ f.derivative.eval c) (h1 : (p : ℤ) ^ n ∣ f.eval c)
    (h2 : (p : ℤ) ^ n ∣ f.eval (c + h)) : (p : ℤ) ^ n ∣ h := by
  obtain ⟨r, hr⟩ := f.binom_expansion c h
  have d : (p : ℤ) ^ n ∣ h * (f.derivative.eval c + r * h) := by
    have := dvd_sub h2 h1
    rwa [hr, show f.eval c + f.derivative.eval c * h + r * h ^ 2 - f.eval c =
      h * (f.derivative.eval c + r * h) by ring] at this
  refine (Nat.prime_iff_prime_int.1 hp).pow_dvd_of_dvd_mul_right n (fun k => hd ?_) d
  exact (dvd_add_left (hh.mul_left r)).1 k

/-- The solutions of `x² = 2` modulo `7^n` over the remainder 3, if one of them is known. -/
theorem root {n : ℕ} (hn : 1 ≤ n) {a : ℤ} (ha : a ≡ 3 [ZMOD 7]) (h : (7 : ℤ) ^ n ∣ a ^ 2 - 2)
    (x : ℤ) : (7 ^ n ∣ x ^ 2 - 2 ∧ x ≡ 3 [ZMOD 7]) ↔ x ≡ a [ZMOD 7 ^ n] := by
  have val (y : ℤ) : (X ^ 2 - 2 : ℤ[X]).eval y = y ^ 2 - 2 := by simp
  constructor
  · rintro ⟨h1, h2⟩
    have k := same (X ^ 2 - 2) (p := 7) (by norm_num) n a (x - a)
      (Int.modEq_iff_dvd.1 (ha.trans h2.symm)) ?_ (by rw [val]; exact h)
      (by rw [val, add_sub_cancel]; exact h1)
    · exact (Int.modEq_iff_dvd.2 k).symm
    · have : (X ^ 2 - 2 : ℤ[X]).derivative.eval a = 2 * a := by simp
      rw [this]
      unfold Int.ModEq at ha
      push_cast
      omega
  · intro e
    refine ⟨?_, (e.of_dvd (dvd_pow_self 7 (by omega))).trans ha⟩
    exact (((e.pow 2).sub_right 2).dvd_iff).2 h

/-- The claim `m8`. -/
theorem certificate :
    (∀ (f : ℤ[X]) (p : ℕ), p.Prime → ∀ (n : ℕ) (c h : ℤ), (p : ℤ) ∣ h →
      ¬ (p : ℤ) ∣ f.derivative.eval c →
      -- the difference of the values, with a bracket that `p` does not divide
      (∃ r : ℤ, f.eval (c + h) - f.eval c = h * (f.derivative.eval c + r * h) ∧
        ¬ (p : ℤ) ∣ f.derivative.eval c + r * h) ∧
      ((p : ℤ) ^ n ∣ f.eval c → (p : ℤ) ^ n ∣ f.eval (c + h) → (p : ℤ) ^ n ∣ h)) ∧
    -- the solutions of `x² = 2` that leave 3 modulo 7
    (∀ x : ℤ, (7 ∣ x ^ 2 - 2 ∧ x ≡ 3 [ZMOD 7]) ↔ x ≡ 3 [ZMOD 7]) ∧
    (∀ x : ℤ, (7 ^ 2 ∣ x ^ 2 - 2 ∧ x ≡ 3 [ZMOD 7]) ↔ x ≡ 10 [ZMOD 49]) ∧
    ∀ x : ℤ, (7 ^ 3 ∣ x ^ 2 - 2 ∧ x ≡ 3 [ZMOD 7]) ↔ x ≡ 108 [ZMOD 343] := by
  refine ⟨fun f p hp n c h hh hd => ⟨?_, same f hp n c h hh hd⟩, ?_, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := f.binom_expansion c h
    exact ⟨r, by rw [hr]; ring, fun k => hd ((dvd_add_left (hh.mul_left r)).1 k)⟩
  · simpa using root (n := 1) le_rfl (a := 3) rfl (by norm_num)
  · simpa using root (n := 2) (by norm_num) (a := 10) rfl (by norm_num)
  · simpa using root (n := 3) (by norm_num) (a := 108) rfl (by norm_num)

end Arche.Developments.WhatWasDropped.Claim8

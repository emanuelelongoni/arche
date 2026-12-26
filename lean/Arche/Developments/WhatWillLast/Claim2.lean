import Arche.Lessons.Padic.Hensel

set_option autoImplicit false

namespace Arche.Developments.WhatWillLast.Claim2

open Polynomial Arche.Lessons.Padic

/-!
Certificate for the claim `m2` of `dev.nt.padic.hensel.what-will-last`, stated in the section
"Shoots that die".

A root modulo `2 ^ n` is an integer `r` such that `2 ^ n` divides `r ^ 2 - 17`. The last three binary
digits of a 2-adic integer are its remainder modulo `2 ^ 3`; the digits 001 are the remainder 1.
-/

/-- A root modulo `2 ^ n` is odd, for `n ≥ 1`. -/
theorem odd_of_root {n : ℕ} (hn : 1 ≤ n) {r : ℤ} (h : (2 : ℤ) ^ n ∣ r ^ 2 - 17) : Odd r := by
  have h2 : (2 : ℤ) ∣ r ^ 2 - 17 := (dvd_pow_self 2 (by omega)).trans h
  by_contra hr
  obtain ⟨k, hk⟩ := (Int.not_odd_iff_even.mp hr).two_dvd
  rw [hk, show (2 * k) ^ 2 - 17 = 2 * (2 * k ^ 2 - 9) + 1 by ring] at h2
  omega

/-- Changing the last digit of a root gives a root, and exactly one of the two lives on. -/
theorem pair {n : ℕ} (hn : 3 ≤ n) {r : ℤ} (h : (2 : ℤ) ^ n ∣ r ^ 2 - 17) :
    (2 : ℤ) ^ n ∣ (r + 2 ^ (n - 1)) ^ 2 - 17 ∧
    (((2 : ℤ) ^ (n + 1) ∣ r ^ 2 - 17 ∧ ¬ (2 : ℤ) ^ (n + 1) ∣ (r + 2 ^ (n - 1)) ^ 2 - 17) ∨
      (¬ (2 : ℤ) ^ (n + 1) ∣ r ^ 2 - 17 ∧ (2 : ℤ) ^ (n + 1) ∣ (r + 2 ^ (n - 1)) ^ 2 - 17)) := by
  obtain ⟨s, hs⟩ := odd_of_root (by omega) h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  obtain ⟨c, hc⟩ := h
  have e : (r + 2 ^ (k + 3 - 1)) ^ 2 - 17 = 2 ^ (k + 3) * (c + r + 2 * 2 ^ k) := by
    rw [show k + 3 - 1 = k + 2 by omega]
    linear_combination hc
  have hp : (2 : ℤ) ^ (k + 3) ≠ 0 := by positivity
  refine ⟨⟨_, e⟩, ?_⟩
  rw [e, hc, pow_succ _ (k + 3), mul_dvd_mul_iff_left hp, mul_dvd_mul_iff_left hp]
  generalize (2 : ℤ) ^ k = q
  omega

/-- There is a 2-adic integer with the square 17 and the last three digits 001. -/
theorem exists_root : ∃ b : ℤ_[2], b ^ 2 = 17 ∧ PadicInt.toZModPow 3 b = 1 := by
  have n2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using PadicInt.norm_p (p := 2)
  have n16 : ‖(16 : ℤ_[2])‖ = 1 / 16 := by
    rw [show (16 : ℤ_[2]) = 2 ^ 4 by norm_num, norm_pow, n2]; norm_num
  let f : ℤ_[2][X] := X ^ 2 - C 17
  have v : f.eval 1 = -16 := by simp [f]; norm_num
  have d : f.derivative.eval 1 = 2 := by simp [f]; norm_num
  obtain ⟨b, ⟨hb, -⟩, hd, -⟩ := Hensel.newton f 1 (by rw [v, d, norm_neg, n16, n2]; norm_num)
  refine ⟨b, sub_eq_zero.mp (by simpa [f] using hb), ?_⟩
  rw [← map_one (PadicInt.toZModPow 3), Hensel.modPow]
  apply (Hensel.boundDvd 3 _).mp
  rw [hd, v, d, norm_neg, n16]
  norm_num [n2]

/-- The claim `m2`. -/
theorem certificate :
    (∀ n : ℕ, 3 ≤ n → ∀ r : ℤ, (2 : ℤ) ^ n ∣ r ^ 2 - 17 →
      -- `r` is odd
      Odd r ∧
      -- with the last digit changed it is a root modulo `2 ^ n` too
      (2 : ℤ) ^ n ∣ (r + 2 ^ (n - 1)) ^ 2 - 17 ∧
      -- exactly one of the two is a root modulo `2 ^ (n + 1)`
      (((2 : ℤ) ^ (n + 1) ∣ r ^ 2 - 17 ∧ ¬ (2 : ℤ) ^ (n + 1) ∣ (r + 2 ^ (n - 1)) ^ 2 - 17) ∨
      (¬ (2 : ℤ) ^ (n + 1) ∣ r ^ 2 - 17 ∧ (2 : ℤ) ^ (n + 1) ∣ (r + 2 ^ (n - 1)) ^ 2 - 17))) ∧
    -- a 2-adic integer with the square 17 and the last three digits 001
    ∃ b : ℤ_[2], b ^ 2 = 17 ∧ PadicInt.toZModPow 3 b = 1 :=
  ⟨fun _ hn _ h => ⟨odd_of_root (by omega) h, pair hn h⟩, exists_root⟩

end Arche.Developments.WhatWillLast.Claim2

import Arche.Lessons.Padic.Squares

set_option autoImplicit false

namespace Arche.Developments.WhatWillLast.Claim5

open Polynomial Arche.Lessons.Padic

/-!
Certificate for the claim `m5` of `dev.nt.padic.hensel.what-will-last`, stated in the section
"What did the dead shoots know?".

The remainder of a 2-adic integer modulo `2 ^ n` is its image under `PadicInt.toZModPow n`.
-/

/-- The size of 2 is one half. -/
theorem norm_two : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using PadicInt.norm_p (p := 2)

/-- Hensel's lemma for `x ^ 2 - 17` at an `a` with the slope of size one half. -/
theorem lift (a : ℤ_[2]) (ha : ‖a‖ = 1) (h : ‖a ^ 2 - 17‖ < 1 / 4) :
    ∃ b : ℤ_[2], b ^ 2 = 17 ∧ ‖b - a‖ < 1 / 2 ∧ ‖b - a‖ = 2 * ‖a ^ 2 - 17‖ ∧
      ∀ c : ℤ_[2], c ^ 2 = 17 → ‖c - a‖ < 1 / 2 → c = b := by
  let f : ℤ_[2][X] := X ^ 2 - C 17
  have v (x : ℤ_[2]) : f.eval x = x ^ 2 - 17 := by simp [f]
  have d : ‖f.derivative.eval a‖ = 1 / 2 := by
    rw [show f.derivative.eval a = 2 * a by simp [f]; left; norm_num, norm_mul, ha, norm_two]
    norm_num
  obtain ⟨b, ⟨hb, hn⟩, hd, hu⟩ := Hensel.newton f a (by rw [v, d]; norm_num at h ⊢; exact h)
  rw [d] at hn hd hu
  rw [v] at hb hd
  refine ⟨b, sub_eq_zero.mp hb, hn, by rw [hd]; ring, fun c hc hcn => hu c ?_ hcn⟩
  rw [v, hc, sub_self]

/-- The one root near 1. -/
theorem near_one : ∃ b : ℤ_[2], (b ^ 2 = 17 ∧ ‖b - 1‖ < 1 / 2) ∧ ‖b - 1‖ = 1 / 8 ∧
    PadicInt.toZModPow 4 b = 9 ∧ ∀ c : ℤ_[2], c ^ 2 = 17 ∧ ‖c - 1‖ < 1 / 2 → c = b := by
  have n16 : ‖(1 : ℤ_[2]) ^ 2 - 17‖ = 1 / 16 := by
    rw [show (1 : ℤ_[2]) ^ 2 - 17 = -2 ^ 4 by norm_num, norm_neg, norm_pow, norm_two]; norm_num
  obtain ⟨b, hb, hn, hd, hu⟩ := lift 1 norm_one (by rw [n16]; norm_num)
  have h8 : ‖b - 1‖ = 1 / 8 := by rw [hd, n16]; norm_num
  refine ⟨b, ⟨hb, hn⟩, h8, ?_, fun c hc => hu c hc.1 hc.2⟩
  -- `b = 1 + 8 y`, and `y` is odd because the distance is exactly 1/8
  obtain ⟨y, hy⟩ := (Hensel.boundDvd 3 (b - 1)).mp (by rw [h8]; norm_num [norm_two])
  have ny : ‖y‖ = 1 := by
    have e := congrArg norm hy
    rw [h8, norm_mul, norm_pow] at e
    norm_num [norm_two] at e
    linarith
  have ry : PadicInt.toZMod y = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _
    ((Squares.unitRed y).mp (PadicInt.isUnit_iff.mpr ny))
  obtain ⟨w, hw⟩ := (Hensel.residue y 1).mp (by rw [ry, map_one])
  rw [← map_ofNat (PadicInt.toZModPow 4) 9, Hensel.modPow]
  refine ⟨w, ?_⟩
  push_cast at hy hw ⊢
  linear_combination hy + 8 * hw

/-- Each root modulo `2 ^ n` stands next to a true root. -/
theorem near_root {n : ℕ} (hn : 3 ≤ n) {r : ℤ} (h : (2 : ℤ) ^ n ∣ r ^ 2 - 17) :
    ∃ b : ℤ_[2], b ^ 2 = 17 ∧ PadicInt.toZModPow (n - 1) b = (r : ZMod (2 ^ (n - 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hv : ‖(r : ℤ_[2]) ^ 2 - 17‖ ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by
    have hd : ((2 : ℕ) : ℤ_[2]) ^ (m + 1) ∣ (r : ℤ_[2]) ^ 2 - 17 := by
      obtain ⟨c, hc⟩ := h
      exact ⟨c, by exact_mod_cast congrArg (Int.cast (R := ℤ_[2])) hc⟩
    have := (Hensel.boundDvd (m + 1) _).mpr hd
    rwa [Nat.cast_ofNat, norm_two] at this
  have hr : ‖(r : ℤ_[2])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt => ?_)
    obtain ⟨k, hk⟩ := (PadicInt.norm_int_lt_one_iff_dvd r).mp hlt
    have h2 : (2 : ℤ) ∣ r ^ 2 - 17 := (dvd_pow_self 2 (by omega)).trans h
    rw [hk, show (((2 : ℕ) : ℤ) * k) ^ 2 - 17 = 2 * (2 * k ^ 2 - 9) + 1 by push_cast; ring] at h2
    omega
  have small : (2 : ℝ)⁻¹ ^ (m + 1) < 1 / 4 := by
    calc (2 : ℝ)⁻¹ ^ (m + 1) ≤ (2 : ℝ)⁻¹ ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ < 1 / 4 := by norm_num
  obtain ⟨b, hb, -, hd, -⟩ := lift r hr (hv.trans_lt small)
  refine ⟨b, hb, ?_⟩
  rw [Nat.add_sub_cancel, ← map_intCast (PadicInt.toZModPow m) r, Hensel.modPow]
  apply (Hensel.boundDvd m _).mp
  rw [hd, Nat.cast_ofNat, norm_two]
  rw [pow_succ (2 : ℝ)⁻¹ m] at hv
  linarith

/-- The claim `m5`. -/
theorem certificate :
    -- exactly one root nearer to 1 than 1/2
    (∃! b : ℤ_[2], b ^ 2 = 17 ∧ ‖b - 1‖ < 1 / 2) ∧
    -- its distance from 1 is 1/8, and it is 9 modulo 16
    (∀ b : ℤ_[2], b ^ 2 = 17 → ‖b - 1‖ < 1 / 2 →
      ‖b - 1‖ = 1 / 8 ∧ PadicInt.toZModPow 4 b = 9) ∧
    -- a root modulo `2 ^ n` agrees with a true root modulo `2 ^ (n - 1)`
    ∀ n : ℕ, 3 ≤ n → ∀ r : ℤ, (2 : ℤ) ^ n ∣ r ^ 2 - 17 →
      ∃ b : ℤ_[2], b ^ 2 = 17 ∧ PadicInt.toZModPow (n - 1) b = (r : ZMod (2 ^ (n - 1))) := by
  obtain ⟨b, hb, h8, h9, hu⟩ := near_one
  exact ⟨⟨b, hb, hu⟩, fun c hc hn => by rw [hu c ⟨hc, hn⟩]; exact ⟨h8, h9⟩,
    fun _ hn _ h => near_root hn h⟩

end Arche.Developments.WhatWillLast.Claim5

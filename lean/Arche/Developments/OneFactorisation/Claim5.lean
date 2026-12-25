import Arche.Lessons.First.W8Division.Exponents
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

namespace Arche.Developments.OneFactorisation.Claim5

open Arche.Lessons.First.W8Division.Exponents (v v_mul v_eq dvd_iff)

/-!
Certificate for the claim `m5` of `dev.nt.division.exponents.one-factorisation`, stated in the
section "Roots".

`v p n` is the exponent of `p` in the integer `n`, the greatest `e` with `p ^ e ∣ n`.
-/

/-- The exponent of `p` in the rational number `r`, taken from its reduced fraction. That every
other fraction gives the same number is the first part of the certificate. -/
def vq (p : ℕ) (r : ℚ) : ℤ := (v p r.num : ℤ) - v p r.den

/-- Two fractions for one number give the same difference of exponents. -/
theorem same_difference {p : ℕ} (hp : p.Prime) {a b c d : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hd : d ≠ 0) (h : (a : ℚ) / b = c / d) : (v p a : ℤ) - v p b = v p c - v p d := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have h1 : a * d = c * b := by exact_mod_cast (div_eq_div_iff hb' hd').mp h
  have h2 := congrArg (v p) h1
  rw [v_mul hp ha hd, v_mul hp hc hb] at h2
  omega

theorem vq_div {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    vq p ((a : ℚ) / b) = v p a - v p b := by
  have hr : (a : ℚ) / b ≠ 0 := div_ne_zero (by exact_mod_cast ha) (by exact_mod_cast hb)
  refine same_difference hp (Rat.num_ne_zero.mpr hr) (by exact_mod_cast Rat.den_ne_zero _) ha hb ?_
  exact_mod_cast Rat.num_div_den ((a : ℚ) / b)

theorem vq_sq {p : ℕ} (hp : p.Prime) {r : ℚ} (hr : r ≠ 0) : vq p (r ^ 2) = 2 * vq p r := by
  have hn : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
  have hd : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have h : r ^ 2 = ((r.num * r.num : ℤ) : ℚ) / ((r.den * r.den : ℤ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den r]
    push_cast
    ring
  rw [h, vq_div hp (mul_ne_zero hn hn) (mul_ne_zero hd hd), v_mul hp hn hn, v_mul hp hd hd, vq]
  push_cast
  ring

/-- The exponent of 3 in 12 is 1. -/
theorem vq_twelve : vq 3 12 = 1 := by
  have h12 : v 3 12 = 1 := v_eq (n' := 4) (by norm_num) (by norm_num) (by norm_num)
  have h1 : v 3 1 = 0 := v_eq (n' := 1) (by norm_num) (by norm_num) (by norm_num)
  have h := vq_div Nat.prime_three (a := 12) (b := 1) (by norm_num) (by norm_num)
  rw [h12, h1] at h
  norm_num at h
  exact h

theorem irrational_sqrt_twelve : Irrational (√12) := by
  rintro ⟨r, hr⟩
  have h : r ^ 2 = 12 := by
    have : ((r : ℝ)) ^ 2 = 12 := by rw [hr]; exact Real.sq_sqrt (by norm_num)
    exact_mod_cast this
  have h0 : r ≠ 0 := by rintro rfl; norm_num at h
  have := vq_sq Nat.prime_three h0
  rw [h, vq_twelve] at this
  omega

/-- The claim `m5`. -/
theorem certificate :
    -- v_p(a) - v_p(b) does not depend on the choice of a and b with r = a/b ...
    (∀ (p : ℕ) (a b c d : ℕ), p.Prime → 0 < a → 0 < b → 0 < c → 0 < d → (a : ℚ) / b = c / d →
      (v p a : ℤ) - v p b = v p c - v p d) ∧
    -- ... and is the number called v_p(r)
    (∀ (p : ℕ) (r : ℚ) (a b : ℕ), p.Prime → 0 < a → 0 < b → r = a / b →
      vq p r = (v p a : ℤ) - v p b) ∧
    -- v_p(r^2) = 2 v_p(r) for positive rational r
    (∀ (p : ℕ) (r : ℚ), p.Prime → 0 < r → vq p (r ^ 2) = 2 * vq p r) ∧
    -- all exponents of the square of a rational number other than 0 are even
    (∀ (p : ℕ) (r : ℚ), p.Prime → r ≠ 0 → 0 < r ^ 2 ∧ Even (vq p (r ^ 2))) ∧
    -- the square root of 12 is irrational
    Irrational (√12) ∧
    -- a positive rational number all of whose exponents are >= 0 is an integer
    (∀ r : ℚ, 0 < r → (∀ p : ℕ, p.Prime → 0 ≤ vq p r) → ∃ n : ℤ, r = n) := by
  refine ⟨fun p a b c d hp ha hb hc hd h => ?_, ?_, fun p r hp hr => vq_sq hp hr.ne',
    fun p r hp hr => ⟨by positivity, ?_⟩, irrational_sqrt_twelve, fun r hr h => ?_⟩
  · exact same_difference hp (by omega) (by omega) (by omega) (by omega)
      (by simpa only [Int.cast_natCast] using h)
  · rintro p r a b hp ha hb rfl
    simpa only [Int.cast_natCast] using vq_div hp (a := a) (b := b) (by omega) (by omega)
  · rw [vq_sq hp hr]
    exact even_two_mul _
  · -- the denominator divides the numerator
    have hn : r.num ≠ 0 := Rat.num_ne_zero.mpr hr.ne'
    have hd : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    obtain ⟨n, hn'⟩ := (dvd_iff hd hn).mpr fun p hp => by
      have := h p hp
      rw [vq] at this
      omega
    refine ⟨n, ?_⟩
    have hd' : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    rw [← Rat.num_div_den r, div_eq_iff hd', mul_comm]
    exact_mod_cast hn'

end Arche.Developments.OneFactorisation.Claim5

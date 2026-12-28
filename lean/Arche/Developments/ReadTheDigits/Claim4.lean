import Arche.Lessons.Next.N1Factoring.Digits

set_option autoImplicit false

namespace Arche.Developments.ReadTheDigits.Claim4

/-!
Certificate for the claim `m4` of `dev.ring.factoring.prime-digits.read-the-digits`: where the
complex zeros of a polynomial lie whose coefficients are digits.
-/

open Polynomial Finset
open Arche.Lessons.Next.N1Factoring

/-- The claim `m4`: `f = a_n X^n + ⋯ + a_0` with `n ≥ 1`, all `a_i` from `0` to `9` and `a_n ≠ 0`.
Every complex zero `z` of `f` with positive real part has `|z| < 4`, every complex zero has a
distance greater than `1` from `10`, and even a distance greater than `6`. If `|z| > 1` and the real
part is positive, then `|z| (|z| - 1) < 9`. -/
theorem certificate (n : ℕ) (a : ℕ → ℕ) (hn : 1 ≤ n) (ha : ∀ i ≤ n, a i ≤ 9) (top : a n ≠ 0)
    (z : ℂ) (hz : ∑ i ∈ range (n + 1), (a i : ℂ) * z ^ i = 0) :
    (0 < z.re → ‖z‖ < 4) ∧ 1 < ‖z - 10‖ ∧ 6 < ‖z - 10‖ ∧
    (0 < z.re → 1 < ‖z‖ → ‖z‖ * (‖z‖ - 1) < 9) := by
  have h : aeval z (Digits.poly a n) = 0 := by simpa [Digits.poly] using hz
  have size : 0 < z.re → 1 < ‖z‖ → ‖z‖ * (‖z‖ - 1) < 9 := by
    intro re big
    have := Digits.root_size (b := 10) hn (by norm_num) ha (by omega) h re big
    norm_num at this
    exact this
  have small : 0 < z.re → ‖z‖ < 4 := by
    intro re
    by_contra! big
    have := size re (by linarith)
    nlinarith
  have far : 6 < ‖z - 10‖ := by
    rw [norm_sub_rev]
    by_cases re : 0 < z.re
    · have t := norm_sub_norm_le (10 : ℂ) z
      have := small re
      rw [show ‖(10 : ℂ)‖ = 10 by simp] at t
      linarith
    · have t := Complex.re_le_norm (10 - z)
      rw [Complex.sub_re, show (10 : ℂ).re = 10 by simp] at t
      linarith
  exact ⟨small, by linarith, far, size⟩

end Arche.Developments.ReadTheDigits.Claim4

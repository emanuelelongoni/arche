import Mathlib.NumberTheory.Niven
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.NeverAgain.Claim6

/-!
Certificate for the claim `m6` of `dev.ring.gauss.directions.never-again`, the problem on polygons.
The proof here is another one than on the page. It uses Niven's theorem: a rational cosine of a
rational multiple of `π` is one of `0`, `1/2`, `-1/2`, `1`, `-1`.
-/

open Complex

/-- The claim `m6`. The second part shows that `n = 4` occurs, with `u = 1` and `v = i`. -/
theorem certificate :
    (∀ (u v : GaussianInt) (n : ℕ), u ≠ 0 → 3 ≤ n →
      (v : ℂ) = u * exp (2 * Real.pi * I / n) → n = 4) ∧
    (((⟨0, 1⟩ : GaussianInt) : ℂ) = ((1 : GaussianInt) : ℂ) * exp (2 * Real.pi * I / (4 : ℕ))) := by
  constructor
  swap
  · rw [show (2 * Real.pi * I / (4 : ℕ) : ℂ) = Real.pi / 2 * I by push_cast; ring, exp_pi_div_two_mul_I]
    simp [GaussianInt.toComplex_def]
  intro u v n hu hn h
  have u0 : normSq (u : ℂ) ≠ 0 := fun e => hu (GaussianInt.toComplex_eq_zero.1 (normSq_eq_zero.1 e))
  have n3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have pp := Real.pi_pos
  set θ : ℝ := 2 / n * Real.pi with hθ
  rw [show (2 * Real.pi * I / n : ℂ) = θ * I by rw [hθ]; push_cast; ring] at h
  -- `v ū = |u|² exp (iθ)` is a Gaussian integer, so the cosine and the sine are rational
  have key : ((v * star u : GaussianInt) : ℂ) = (normSq (u : ℂ) : ℝ) * exp (θ * I) := by
    rw [map_mul, GaussianInt.toComplex_star, h, ← mul_conj]; ring
  have c : Real.cos θ = ((((v * star u).re : ℚ) / (u.norm : ℚ) : ℚ) : ℝ) := by
    have := congrArg re key
    rw [re_ofReal_mul, exp_ofReal_mul_I_re, ← GaussianInt.intCast_re] at this
    push_cast
    rw [GaussianInt.intCast_real_norm, this]
    field_simp
  have s : Real.sin θ = ((((v * star u).im : ℚ) / (u.norm : ℚ) : ℚ) : ℝ) := by
    have := congrArg im key
    rw [im_ofReal_mul, exp_ofReal_mul_I_im, ← GaussianInt.intCast_im] at this
    push_cast
    rw [GaussianInt.intCast_real_norm, this]
    field_simp
  generalize ((v * star u).re : ℚ) / (u.norm : ℚ) = x at c
  generalize ((v * star u).im : ℚ) / (u.norm : ℚ) = y at s
  have pos : 0 < θ := by positivity
  have lt : θ < Real.pi := by
    rw [hθ, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  have s0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi pos lt
  have one := Real.sin_sq_add_cos_sq θ
  -- `3/4` is not the square of a rational number
  have no : y ^ 2 ≠ 3 / 4 := fun e => by
    have q : IsSquare (3 : ℚ) := ⟨2 * y, by linear_combination -4 * e⟩
    exact absurd q (by norm_num)
  have half : Real.cos θ ^ 2 ≠ 1 / 4 := fun e => no (by
    have : ((y ^ 2 : ℚ) : ℝ) = ((3 / 4 : ℚ) : ℝ) := by
      push_cast; rw [← s]; linarith
    exact_mod_cast this)
  have cases := niven (θ := θ) ⟨2 / n, by rw [hθ]; push_cast; ring⟩ ⟨x, c⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at cases
  have zero : Real.cos θ = 0 := by
    rcases cases with e | e | e | e | e
    · rw [e] at one; nlinarith
    · exact absurd (by rw [e]; norm_num) half
    · exact e
    · exact absurd (by rw [e]; norm_num) half
    · rw [e] at one; nlinarith
  have half_pi : θ = Real.pi / 2 := by
    refine Real.injOn_cos ⟨pos.le, lt.le⟩ ⟨by linarith, by linarith⟩ ?_
    rw [zero, Real.cos_pi_div_two]
  have : (n : ℝ) = 4 := by
    rw [hθ] at half_pi
    have n0 : (n : ℝ) ≠ 0 := by linarith
    field_simp at half_pi
    linarith
  exact_mod_cast this

end Arche.Developments.NeverAgain.Claim6

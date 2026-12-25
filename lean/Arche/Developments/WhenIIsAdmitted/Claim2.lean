import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.WhenIIsAdmitted.Claim2

/-!
Certificate for the claim `m2` of `dev.nt.whole.gaussian-table.when-i-is-admitted`, stated in the
section "The nearest point".

A Gaussian integer `k` is read as a complex number by the embedding `GaussianInt → ℂ`, written
`(k : ℂ)`. The number `√-5` is `√5 i`.
-/

open Complex

/-- The norm `N(a + bi) = a ^ 2 + b ^ 2`. -/
def N (z : GaussianInt) : ℤ := z.re ^ 2 + z.im ^ 2

/-- The complex number `√-5`. -/
noncomputable def θ : ℂ := (√5 : ℝ) * I

lemma θ_sq : θ ^ 2 = -5 := by
  have h : ((√5 : ℝ) : ℂ) ^ 2 = 5 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [θ, mul_pow, h, I_sq]; ring

lemma norm_coe (z : GaussianInt) : ‖(z : ℂ)‖ ^ 2 = N z := by
  rw [Complex.sq_norm, ← GaussianInt.intCast_real_norm, Zsqrtd.norm_def, N]
  push_cast; ring

/-- Round both coordinates. -/
lemma nearest (z : ℂ) : ∃ k : GaussianInt, ‖z - (k : ℂ)‖ ^ 2 ≤ 1 / 2 := by
  refine ⟨⟨round z.re, round z.im⟩, ?_⟩
  have h1 := abs_le.mp (abs_sub_round z.re)
  have h2 := abs_le.mp (abs_sub_round z.im)
  rw [Complex.sq_norm, normSq_apply, sub_re, sub_im, GaussianInt.re_toComplex,
    GaussianInt.im_toComplex]
  nlinarith

lemma middle (a b : ℤ) : ‖(1 + θ) / 2 - (a + b * θ)‖ ^ 2 =
    ((1 - 2 * a : ℤ) ^ 2 + 5 * (1 - 2 * b : ℤ) ^ 2 : ℝ) / 4 := by
  have h : (1 + θ) / 2 - (a + b * θ) = ⟨1 / 2 - a, (1 / 2 - b) * √5⟩ := by
    apply Complex.ext
    · simp [θ]
    · simp [θ]; ring
  have s : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  rw [h, Complex.sq_norm, normSq_mk]
  push_cast
  linear_combination (1 / 2 - (b : ℝ)) ^ 2 * s

lemma one_le_odd (a : ℤ) : (1 : ℝ) ≤ ((1 - 2 * a : ℤ) : ℝ) ^ 2 := by
  have h : 0 < (1 - 2 * a) ^ 2 := by
    have : 1 - 2 * a ≠ 0 := by omega
    positivity
  exact_mod_cast h

/-- The claim `m2`. -/
theorem certificate :
    -- every complex number has a Gaussian integer at a squared distance of at most `1/2`
    (∀ z : ℂ, ∃ k : GaussianInt, ‖z - (k : ℂ)‖ ^ 2 ≤ 1 / 2) ∧
    -- division with a remainder whose norm is at most half the norm of the divisor
    (∀ α β : GaussianInt, β ≠ 0 → ∃ k : GaussianInt, 2 * N (α - k * β) ≤ N β) ∧
    -- `θ` is a square root of `-5`; the middle point `(1 + √-5)/2` has the squared distance at
    -- least `3/2` from every `a + b √-5`
    (θ ^ 2 = -5 ∧ (∀ a b : ℤ, 3 / 2 ≤ ‖(1 + θ) / 2 - (a + b * θ)‖ ^ 2) ∧
      -- with equality for `a = b = 0`
      ‖(1 + θ) / 2 - (((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * θ)‖ ^ 2 = 3 / 2) := by
  refine ⟨nearest, fun α β hβ => ?_, θ_sq, fun a b => ?_, ?_⟩
  · obtain ⟨k, hk⟩ := nearest ((α : ℂ) / β)
    refine ⟨k, ?_⟩
    have nz : (β : ℂ) ≠ 0 := mt GaussianInt.toComplex_eq_zero.mp hβ
    have e : ((α - k * β : GaussianInt) : ℂ) = ((α : ℂ) / β - k) * β := by
      rw [GaussianInt.toComplex_sub, GaussianInt.toComplex_mul, sub_mul, div_mul_cancel₀ _ nz]
    have h : (2 * N (α - k * β) : ℝ) ≤ N β := by
      rw [← norm_coe, ← norm_coe, e, norm_mul, mul_pow]
      nlinarith [sq_nonneg ‖(β : ℂ)‖]
    exact_mod_cast h
  · rw [middle]
    linarith [one_le_odd a, one_le_odd b]
  · rw [middle]; norm_num

end Arche.Developments.WhenIIsAdmitted.Claim2

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Real.Irrational

set_option autoImplicit false

namespace Arche.Drills.Items.LiliesAtNoon

/-!
Certificates for two drills of `library/drills/dev.ana.exp.powers.lilies-at-noon.yaml`.

The function is any function on the real line that obeys the rule. It is not assumed continuous.
-/

section Rule

variable {f : ℝ → ℝ} (rule : ∀ x y, f (x + y) = f x * f y)
include rule

/-- The value at `x` is the square of the value at half of `x`. -/
theorem half_sq (x : ℝ) : f (x / 2) ^ 2 = f x := by
  rw [pow_two, ← rule, add_halves]

/-- If one value is not `0`, every value is positive. -/
theorem pos {a : ℝ} (ha : f a ≠ 0) (x : ℝ) : 0 < f x := by
  have h : ∀ y, f y ≠ 0 := fun y h0 => ha (by
    rw [show a = y + (a - y) by ring, rule, h0, zero_mul])
  rw [← half_sq rule]
  have := h (x / 2)
  positivity

theorem zero {a : ℝ} (ha : f a ≠ 0) : f 0 = 1 := by
  have h := rule 0 0
  rw [add_zero] at h
  exact mul_left_cancel₀ (pos rule ha 0).ne' (by rw [← h, mul_one])

theorem neg {a : ℝ} (ha : f a ≠ 0) (x : ℝ) : f (-x) = (f x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← rule, neg_add_cancel, zero rule ha]

theorem three_mul' (x : ℝ) : f (3 * x) = f x ^ 3 := by
  rw [show 3 * x = x + x + x by ring, rule, rule]
  ring

end Rule

/-- `values-from-the-rule`: if `f (x + y) = f x · f y` for all real `x`, `y`, and `f 2 = 9`, then
`f 1 = 3`, `f 0 = 1`, `f (-1) = 1/3` and `f 3 = 27`. Also proved: `(f 1)² = f 2`, every value is the
square of the value at half the place, is not `0` and is positive. Such a function exists: `3ˣ`. -/
theorem values_from_the_rule :
    (∀ f : ℝ → ℝ, (∀ x y, f (x + y) = f x * f y) → f 2 = 9 →
      (f 1 = 3 ∧ f 0 = 1 ∧ f (-1) = 1 / 3 ∧ f 3 = 27) ∧
      f 1 ^ 2 = f 2 ∧ (∀ x, f x = f (x / 2) ^ 2) ∧ (∀ x, f x ≠ 0) ∧ ∀ x, 0 < f x) ∧
    ∃ f : ℝ → ℝ, (∀ x y, f (x + y) = f x * f y) ∧ f 2 = 9 := by
  refine ⟨fun f rule h2 => ?_, fun x => 3 ^ x, fun x y => Real.rpow_add (by norm_num) x y, ?_⟩
  · have ha : f 2 ≠ 0 := by rw [h2]; norm_num
    have hs : f 1 ^ 2 = f 2 := by
      have := half_sq rule 2
      rwa [show (2 : ℝ) / 2 = 1 by norm_num] at this
    have hp := pos rule ha
    have h1 : f 1 = 3 := by nlinarith [hp 1]
    refine ⟨⟨h1, zero rule ha, ?_, ?_⟩, hs, fun x => (half_sq rule x).symm, fun x => (hp x).ne', hp⟩
    · rw [neg rule ha, h1]; norm_num
    · have := three_mul' rule 1
      rw [mul_one, h1] at this
      rw [this]; norm_num
  · norm_num

/-- There is a function that obeys the rule and has the values `2` at `1` and `3` at `√2`. It is the
exponential of a map that is linear over the rational numbers. -/
theorem exists_free : ∃ f : ℝ → ℝ, (∀ x y, f (x + y) = f x * f y) ∧ f 1 = 2 ∧ f √2 = 3 := by
  have li : LinearIndependent ℚ ![(1 : ℝ), √2] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    rw [Rat.smul_def, Rat.smul_def, mul_one] at h
    have ht : t = 0 := by
      by_contra ht
      refine irrational_sqrt_two ⟨-s / t, ?_⟩
      have : (t : ℝ) ≠ 0 := by exact_mod_cast ht
      push_cast
      rw [div_eq_iff this]
      linarith
    subst ht
    refine ⟨?_, rfl⟩
    simpa using h
  let b := Module.Basis.span li
  obtain ⟨g, hg⟩ := (b.constr ℚ ![Real.log 2, Real.log 3]).exists_extend
  have val : ∀ i, g (![(1 : ℝ), √2] i) = ![Real.log 2, Real.log 3] i := fun i => by
    have h := LinearMap.congr_fun hg (b i)
    rw [b.constr_basis] at h
    rw [← h, LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.span_apply]
  have v0 : g 1 = Real.log 2 := val 0
  have v1 : g √2 = Real.log 3 := val 1
  refine ⟨fun x => Real.exp (g x), fun x y => ?_, ?_, ?_⟩
  · simp only [map_add, Real.exp_add]
  · show Real.exp (g 1) = 2
    rw [v0, Real.exp_log (by norm_num)]
  · show Real.exp (g √2) = 3
    rw [v1, Real.exp_log (by norm_num)]

/-- `free-at-root-two`: if `f (x + y) = f x · f y` for all real `x`, `y`, `f 1 = 2` and `f √2 = 3`,
then `f (3 - 2√2) = 8/9`, `f √18 = 27` and `(f (1/√2))² = 3`. The steps: `8/9 = 2³ · 3⁻²`,
`√18 = 3√2`, `27 = 3³`, and `1/√2` is half of `√2`. Also proved: `0.17 < 3 - 2√2 < 0.18` and
`8/9 < 1 = f 0`, so at this later time the value is smaller than at `0`. Such functions exist. -/
theorem free_at_root_two :
    (∀ f : ℝ → ℝ, (∀ x y, f (x + y) = f x * f y) → f 1 = 2 → f √2 = 3 →
      (f (3 - 2 * √2) = 8 / 9 ∧ f √18 = 27 ∧ f (1 / √2) ^ 2 = 3) ∧
      f 0 = 1 ∧ f (3 - 2 * √2) < f 0) ∧
    ((2 : ℝ) ^ 3 * (3 ^ 2)⁻¹ = 8 / 9 ∧ √18 = 3 * √2 ∧ (3 : ℝ) ^ 3 = 27 ∧ 1 / √2 = √2 / 2) ∧
    (0.17 < 3 - 2 * √2 ∧ 3 - 2 * √2 < 0.18 ∧ 0 < 3 - 2 * √2 ∧ (8 / 9 : ℝ) < 1) ∧
    ∃ f : ℝ → ℝ, (∀ x y, f (x + y) = f x * f y) ∧ f 1 = 2 ∧ f √2 = 3 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √2 := by positivity
  have h18 : √18 = 3 * √2 := by
    rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  have hh : 1 / √2 = √2 / 2 := by
    rw [div_eq_div_iff h0.ne' (by norm_num)]
    linarith
  have b1 : 0.17 < 3 - 2 * √2 := by nlinarith
  have b2 : 3 - 2 * √2 < 0.18 := by nlinarith
  refine ⟨fun f rule h1 h2 => ?_, ⟨by norm_num, h18, by norm_num, hh⟩,
    ⟨b1, b2, by linarith, by norm_num⟩, exists_free⟩
  have ha : f 1 ≠ 0 := by rw [h1]; norm_num
  have e : f (3 - 2 * √2) = 8 / 9 := by
    rw [show 3 - 2 * √2 = 3 * 1 + -(√2 + √2) by ring, rule, neg rule ha, three_mul' rule, rule, h1,
      h2]
    norm_num
  have z := zero rule ha
  refine ⟨⟨e, ?_, ?_⟩, z, ?_⟩
  · rw [h18, three_mul' rule, h2]; norm_num
  · rw [hh, half_sq rule, h2]
  · rw [e, z]; norm_num

end Arche.Drills.Items.LiliesAtNoon

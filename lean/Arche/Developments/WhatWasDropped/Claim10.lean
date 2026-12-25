import Arche.Developments.WhatWasDropped.Basic
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatWasDropped.Claim10

/-!
Certificate for the claim `m10` of `dev.ana.deriv.newton.what-was-dropped`, stated in the section
"Which root?": the real walk for `x² + 1`, and the margin note on three roots. The walks are made in
the complex numbers.
-/

open Polynomial Filter Topology Complex

/-- Newton's step for `z³ - 1` at a real point, as a real number. -/
noncomputable def g (x : ℝ) : ℝ := x - (x ^ 3 - 1) / (3 * x ^ 2)

theorem step_eq (x : ℝ) : newton (X ^ 3 - 1 : ℂ[X]) x = (g x : ℂ) := by
  simp [newton, g]
  norm_num

theorem slope (z : ℂ) : (X ^ 3 - 1 : ℂ[X]).derivative.eval z = 3 * z ^ 2 := by
  simp
  norm_num

theorem walk_eq (x : ℝ) (n : ℕ) : (newton (X ^ 3 - 1 : ℂ[X]))^[n] x = ((g^[n] x : ℝ) : ℂ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_eq]

/-- To the right of 1 the distance from 1 is multiplied by at most 2/3. -/
theorem right {x : ℝ} (hx : 1 ≤ x) : 1 ≤ g x ∧ g x - 1 ≤ 2 / 3 * (x - 1) := by
  have pos : 0 < x := by linarith
  have e : g x - 1 = (x - 1) ^ 2 * (2 * x + 1) / (3 * x ^ 2) := by
    unfold g; field_simp; ring
  constructor
  · rw [← sub_nonneg, e]; positivity
  · rw [e, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (by linarith : 0 ≤ x + 1)]

theorem start : 1 ≤ g (-0.1) := by unfold g; norm_num

theorem large (n : ℕ) : 1 ≤ g^[n + 1] (-0.1) := by
  induction n with
  | zero => exact start
  | succ n ih => rw [Function.iterate_succ_apply']; exact (right ih).1

theorem arrives : Tendsto (fun n => g^[n] (-0.1)) atTop (𝓝 1) := by
  refine (tendsto_add_atTop_iff_nat 1).1 (tendsto_of_shrinking (q := 2 / 3) (by norm_num)
    (by norm_num) large fun n => ?_)
  rw [Function.iterate_succ_apply' g (n + 1)]
  exact (right (large n)).2

/-- The other two cube roots of 1. -/
theorem roots (w : ℂ) : (w ^ 3 = 1 ∧ w ≠ 1) ↔
    w = ⟨-1 / 2, √3 / 2⟩ ∨ w = ⟨-1 / 2, -(√3 / 2)⟩ := by
  have sq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have fac : w ^ 2 + w + 1 = (w - ⟨-1 / 2, √3 / 2⟩) * (w - ⟨-1 / 2, -(√3 / 2)⟩) := by
    apply Complex.ext <;> simp [pow_two] <;> nlinarith
  rw [← sub_eq_zero (b := (⟨-1 / 2, √3 / 2⟩ : ℂ)), ← sub_eq_zero (b := (⟨-1 / 2, -(√3 / 2)⟩ : ℂ)),
    ← mul_eq_zero, ← fac]
  constructor
  · rintro ⟨h, h1⟩
    refine (mul_eq_zero.1 (?_ : (w - 1) * (w ^ 2 + w + 1) = 0)).resolve_left (sub_ne_zero.2 h1)
    linear_combination h
  · intro h
    refine ⟨by linear_combination (w - 1) * h, ?_⟩
    rintro rfl
    norm_num at h

/-- The claim `m10`. -/
theorem certificate :
    -- the step for `x² + 1` at a real point is real, and is as in the text
    (∀ x : ℝ, x ≠ 0 → newton (X ^ 2 + 1 : ℝ[X]) x = (x - 1 / x) / 2 ∧
      newton (X ^ 2 + 1 : ℂ[X]) x = (((x - 1 / x) / 2 : ℝ) : ℂ)) ∧
    -- the real line is the line in the middle between `i` and `-i`
    (∀ z : ℂ, ‖z - I‖ = ‖z - -I‖ ↔ ∃ x : ℝ, z = x) ∧
    -- the walk for `z³ = 1` from -0.1 is defined for ever
    (∀ n : ℕ, (X ^ 3 - 1 : ℂ[X]).derivative.eval
      ((newton (X ^ 3 - 1 : ℂ[X]))^[n] ((-0.1 : ℝ) : ℂ)) ≠ 0) ∧
    -- and goes to 1
    Tendsto (fun n => (newton (X ^ 3 - 1 : ℂ[X]))^[n] ((-0.1 : ℝ) : ℂ)) atTop (𝓝 1) ∧
    -- there are two other cube roots of 1, and -0.1 is nearer to each of them
    (∃ v w : ℂ, v ≠ w ∧ ∀ u : ℂ, (u ^ 3 = 1 ∧ u ≠ 1) ↔ u = v ∨ u = w) ∧
    ∀ w : ℂ, w ^ 3 = 1 → w ≠ 1 → ‖((-0.1 : ℝ) : ℂ) - w‖ < ‖((-0.1 : ℝ) : ℂ) - 1‖ := by
  have pos : 0 < √3 := by positivity
  have sq : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  refine ⟨fun x hx => ?_, fun z => ?_, fun n => ?_, ?_, ⟨_, _, ?_, roots⟩, fun w h1 h2 => ?_⟩
  · have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    constructor
    · simp [newton]; field_simp; ring
    · simp [newton]; field_simp; ring
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, neg_re, neg_im, I_re, I_im]
    constructor
    · intro h
      exact ⟨z.re, Complex.ext rfl (by simp only [ofReal_im]; linarith)⟩
    · rintro ⟨x, rfl⟩
      simp
  · rw [walk_eq, slope]
    have : g^[n] (-0.1) ≠ 0 := by
      cases n with
      | zero => norm_num
      | succ n => linarith [large n]
    simpa using this
  · simp only [walk_eq]
    exact_mod_cast (continuous_ofReal.tendsto 1).comp arrives
  · intro h
    have := congrArg Complex.im h
    dsimp only at this
    linarith
  · rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      normSq_apply, normSq_apply]
    rcases (roots w).1 ⟨h1, h2⟩ with rfl | rfl <;>
    · simp only [sub_re, sub_im, ofReal_re, ofReal_im, one_re, one_im]
      nlinarith

end Arche.Developments.WhatWasDropped.Claim10

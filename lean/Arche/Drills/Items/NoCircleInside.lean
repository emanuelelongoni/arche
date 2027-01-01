import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

namespace Arche.Drills.Items.NoCircleInside

/-!
Certificates for two drills of `library/drills/dev.ana.exp.circle.no-circle-inside.yaml`.

A slope is a derivative at a point, `HasDerivAt`, so that a function has the slopes named here and
not only a default value.
-/

open Real

/-- The three conditions: `f 0 = 0`, `f' 0 = 6`, and `f'' = -9 f` everywhere. -/
def Fits (f : ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ ∃ f' : ℝ → ℝ, (∀ t, HasDerivAt f (f' t) t) ∧ f' 0 = 6 ∧
    ∀ t, HasDerivAt f' (-9 * f t) t

/-- The slope of `a sin (k t)` is `k a cos (k t)`. -/
theorem slope_sin (a k t : ℝ) :
    HasDerivAt (fun t => a * sin (k * t)) (k * a * cos (k * t)) t := by
  have h := (((hasDerivAt_id t).const_mul k).sin).const_mul a
  simp only [id, mul_one] at h
  convert h using 1
  ring

/-- The slope of `a cos (k t)` is `-k a sin (k t)`. -/
theorem slope_cos (a k t : ℝ) :
    HasDerivAt (fun t => a * cos (k * t)) (-(k * a) * sin (k * t)) t := by
  have h := (((hasDerivAt_id t).const_mul k).cos).const_mul a
  simp only [id, mul_one] at h
  convert h using 1
  ring

/-- `slopes-with-a-factor`: `2 sin 3t` has the value `0` and the slope `6` at `0` and `f'' = -9f`,
and none of `6 sin 3t`, `6 sin t`, `2 cos 3t` has all three. The explanation: `a sin 3t` has the
slope `3a cos 3t`, whose slope is `-9a sin 3t`; the slope at `0` is `3a`, and it is `6` only for `a
= 2`. The notes: the slope of `6 sin 3t` at `0` is `18`; `6 sin t` has the value `0` and the slope
`6` at `0`, but `f'' = -f`, and this is not `-9f`; `2 cos 3t` has `f'' = -9f`, but the value `2` at
`0`, which is its greatest value. -/
theorem slopes_with_a_factor :
    (Fits (fun t => 2 * sin (3 * t)) ∧ ¬ Fits (fun t => 6 * sin (3 * t)) ∧
      ¬ Fits (fun t => 6 * sin t) ∧ ¬ Fits (fun t => 2 * cos (3 * t))) ∧
    (∀ a t : ℝ, HasDerivAt (fun t => a * sin (3 * t)) (3 * a * cos (3 * t)) t ∧
      HasDerivAt (fun t => 3 * a * cos (3 * t)) (-9 * a * sin (3 * t)) t) ∧
    (∀ a : ℝ, 3 * a * cos (3 * 0) = 3 * a ∧ (3 * a = 6 ↔ a = 2)) ∧
    HasDerivAt (fun t => 6 * sin (3 * t)) 18 0 ∧
    (6 * sin 0 = 0 ∧ HasDerivAt (fun t => 6 * sin t) 6 0 ∧
      (∀ t, HasDerivAt (fun t => 6 * sin t) (6 * cos t) t ∧
        HasDerivAt (fun t => 6 * cos t) (-(6 * sin t)) t) ∧
      ∃ t, -(6 * sin t) ≠ -9 * (6 * sin t)) ∧
    ((∀ t, HasDerivAt (fun t => 2 * cos (3 * t)) (-6 * sin (3 * t)) t ∧
        HasDerivAt (fun t => -6 * sin (3 * t)) (-9 * (2 * cos (3 * t))) t) ∧
      2 * cos (3 * 0) = 2 ∧ ∀ t, 2 * cos (3 * t) ≤ 2) := by
  have A : ∀ a t : ℝ, HasDerivAt (fun t => a * sin (3 * t)) (3 * a * cos (3 * t)) t ∧
      HasDerivAt (fun t => 3 * a * cos (3 * t)) (-9 * a * sin (3 * t)) t := fun a t =>
    ⟨slope_sin a 3 t, by convert slope_cos (3 * a) 3 t using 1; ring⟩
  have B : ∀ t, HasDerivAt (fun t => 6 * sin t) (6 * cos t) t ∧
      HasDerivAt (fun t => 6 * cos t) (-(6 * sin t)) t := fun t =>
    ⟨(hasDerivAt_sin t).const_mul 6, by
      convert (hasDerivAt_cos t).const_mul 6 using 1; ring⟩
  have e18 : HasDerivAt (fun t => 6 * sin (3 * t)) 18 0 := by
    convert (A 6 0).1 using 1
    norm_num
  have ne : -(6 * sin (π / 2)) ≠ -9 * (6 * sin (π / 2)) := by
    rw [sin_pi_div_two]; norm_num
  refine ⟨⟨⟨by simp, _, fun t => (A 2 t).1, by norm_num, fun t => ?_⟩, ?_, ?_, ?_⟩, A, fun a => ?_,
    e18, ⟨by simp, ?_, B, _, ne⟩, fun t => ⟨?_, ?_⟩, by norm_num, fun t => ?_⟩
  · convert (A 2 t).2 using 1
    ring
  · rintro ⟨-, f', h1, h2, -⟩
    have := (h1 0).unique e18
    rw [h2] at this
    norm_num at this
  · rintro ⟨-, f', h1, -, h3⟩
    have e : f' = fun t => 6 * cos t := funext fun t => (h1 t).unique (B t).1
    subst e
    exact ne (((B _).2.unique (h3 _)))
  · rintro ⟨h, -⟩
    norm_num at h
  · refine ⟨by simp, ?_⟩
    constructor <;> intro h <;> linarith
  · convert (B 0).1 using 1
    simp
  · convert slope_cos 2 3 t using 1
    ring
  · convert slope_sin (-6) 3 t using 1
    ring
  · linarith [cos_le_one (3 * t)]

/-- A function on the real line is constant. -/
def Constant (g : ℝ → ℝ) : Prop := ∃ c, ∀ t, g t = c

/-- A function with the slope `0` everywhere has everywhere its value at `0`. -/
theorem eq_at_zero {g : ℝ → ℝ} (h : ∀ t, HasDerivAt g 0 t) (t : ℝ) : g t = g 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0

/-- `constant-combination`: let `f` be any real function with the slopes `f'`, whose slopes are
`-f`. Then `f² + (f')²`, `f cos t - f' sin t` and `f sin t + f' cos t` are constant. Their slopes
are the sums of the explanation, with `f''` for `-f`, and these are `0`; the second and the third
constant are `f 0` and `f' 0`; and `f = f(0) cos t + f'(0) sin t`. The function `f · f'` need not be
constant: for `f = sin`, which has `f'' = -f`, it is `sin t cos t`, with the value `0` at `0` and
`1/2` at `π/4`. -/
theorem constant_combination :
    (∀ f f' f'' : ℝ → ℝ, (∀ t, HasDerivAt f (f' t) t) → (∀ t, HasDerivAt f' (f'' t) t) →
      (∀ t, f'' t = -f t) →
      (Constant (fun t => f t ^ 2 + f' t ^ 2) ∧ Constant (fun t => f t * cos t - f' t * sin t) ∧
        Constant (fun t => f t * sin t + f' t * cos t)) ∧
      (∀ t, HasDerivAt (fun t => f t ^ 2 + f' t ^ 2) (2 * f t * f' t + 2 * f' t * f'' t) t ∧
        2 * f t * f' t + 2 * f' t * f'' t = 0) ∧
      (∀ t, HasDerivAt (fun t => f t * cos t - f' t * sin t)
          (f' t * cos t - f t * sin t - f'' t * sin t - f' t * cos t) t ∧
        f' t * cos t - f t * sin t - f'' t * sin t - f' t * cos t = 0) ∧
      (∀ t, HasDerivAt (fun t => f t * sin t + f' t * cos t)
          (f' t * sin t + f t * cos t + f'' t * cos t - f' t * sin t) t ∧
        f' t * sin t + f t * cos t + f'' t * cos t - f' t * sin t = 0) ∧
      (∀ t, f t * cos t - f' t * sin t = f 0) ∧ (∀ t, f t * sin t + f' t * cos t = f' 0) ∧
      ∀ t, f t = f 0 * cos t + f' 0 * sin t) ∧
    ((∀ t, HasDerivAt sin (cos t) t) ∧ (∀ t, HasDerivAt cos (-sin t) t) ∧
      sin 0 * cos 0 = 0 ∧ sin (π / 4) * cos (π / 4) = 1 / 2 ∧
      ¬ Constant (fun t => sin t * cos t)) := by
  have v0 : sin 0 * cos 0 = 0 := by simp
  have v1 : sin (π / 4) * cos (π / 4) = 1 / 2 := by
    rw [sin_pi_div_four, cos_pi_div_four]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  refine ⟨fun f f' f'' h h' e => ?_, hasDerivAt_sin, hasDerivAt_cos, v0, v1, ?_⟩
  · have d1 : ∀ t, HasDerivAt (fun t => f t ^ 2 + f' t ^ 2)
        (2 * f t * f' t + 2 * f' t * f'' t) t ∧ 2 * f t * f' t + 2 * f' t * f'' t = 0 := fun t =>
      ⟨by convert ((h t).pow 2).add ((h' t).pow 2) using 1; norm_num, by rw [e]; ring⟩
    have d2 : ∀ t, HasDerivAt (fun t => f t * cos t - f' t * sin t)
        (f' t * cos t - f t * sin t - f'' t * sin t - f' t * cos t) t ∧
        f' t * cos t - f t * sin t - f'' t * sin t - f' t * cos t = 0 := fun t =>
      ⟨by convert ((h t).mul (hasDerivAt_cos t)).sub ((h' t).mul (hasDerivAt_sin t)) using 1; ring,
        by rw [e]; ring⟩
    have d3 : ∀ t, HasDerivAt (fun t => f t * sin t + f' t * cos t)
        (f' t * sin t + f t * cos t + f'' t * cos t - f' t * sin t) t ∧
        f' t * sin t + f t * cos t + f'' t * cos t - f' t * sin t = 0 := fun t =>
      ⟨by convert ((h t).mul (hasDerivAt_sin t)).add ((h' t).mul (hasDerivAt_cos t)) using 1; ring,
        by rw [e]; ring⟩
    have c1 := eq_at_zero fun t => (d1 t).2 ▸ (d1 t).1
    have c2 : ∀ t, f t * cos t - f' t * sin t = f 0 := fun t => by
      have h0 := eq_at_zero (fun t => (d2 t).2 ▸ (d2 t).1) t
      refine h0.trans ?_
      show _ = f 0
      rw [cos_zero, sin_zero]
      ring
    have c3 : ∀ t, f t * sin t + f' t * cos t = f' 0 := fun t => by
      have h0 := eq_at_zero (fun t => (d3 t).2 ▸ (d3 t).1) t
      refine h0.trans ?_
      show _ = f' 0
      rw [cos_zero, sin_zero]
      ring
    refine ⟨⟨⟨_, c1⟩, ⟨_, c2⟩, ⟨_, c3⟩⟩, d1, d2, d3, c2, c3, fun t => ?_⟩
    linear_combination cos t * c2 t + sin t * c3 t - f t * sin_sq_add_cos_sq t
  · rintro ⟨c, hc⟩
    have h0 := hc 0
    have h1 := hc (π / 4)
    simp only [v0, v1] at h0 h1
    linarith

end Arche.Drills.Items.NoCircleInside

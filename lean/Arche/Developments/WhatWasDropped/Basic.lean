import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

set_option autoImplicit false

/-!
Words shared by the certificates of the prose of `dev.ana.deriv.newton.what-was-dropped`.
-/

namespace Arche.Developments.WhatWasDropped

open Polynomial Filter Topology

/-- One step of Newton's method for the polynomial `f`, `x - f(x)/f'(x)`. It is meant for points `x`
with `f'(x) ≠ 0`. -/
noncomputable def newton {K : Type*} [Field K] (f : K[X]) (x : K) : K :=
  x - f.eval x / f.derivative.eval x

/-- The step for the square root of two: the mean of `x` and `2/x`. -/
noncomputable def side (x : ℝ) : ℝ := (x + 2 / x) / 2

/-- For `x ≠ 0` it is Newton's step for `x² - 2`. -/
theorem side_eq_newton {x : ℝ} (hx : x ≠ 0) : side x = newton (X ^ 2 - 2 : ℝ[X]) x := by
  simp [side, newton]
  field_simp
  ring

/-- A sequence of real numbers `≥ m` whose distance from `m` is multiplied at each step by at most
`q < 1` tends to `m`. -/
theorem tendsto_of_shrinking {u : ℕ → ℝ} {m q : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (h0 : ∀ n, m ≤ u n)
    (h : ∀ n, u (n + 1) - m ≤ q * (u n - m)) : Tendsto u atTop (𝓝 m) := by
  have b (n : ℕ) : u n - m ≤ q ^ n * (u 0 - m) := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc u (n + 1) - m ≤ q * (u n - m) := h n
        _ ≤ q * (q ^ n * (u 0 - m)) := mul_le_mul_of_nonneg_left ih q0
        _ = q ^ (n + 1) * (u 0 - m) := by ring
  have z : Tendsto (fun n : ℕ => q ^ n * (u 0 - m)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).mul_const (u 0 - m)
  have := (squeeze_zero (fun n => sub_nonneg.2 (h0 n)) b z).add_const m
  simpa using this

end Arche.Developments.WhatWasDropped

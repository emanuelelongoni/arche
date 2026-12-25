import Arche.Developments.WhatWasDropped.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatWasDropped.Claim11

/-!
Certificate for the claim `m11` of `dev.ana.deriv.newton.what-was-dropped`, stated in the problem
"Dividing without dividing".
-/

open Filter Topology

/-- The step `x (2 - a x)`, in any ring. -/
def step {R : Type*} [Ring R] (a x : R) : R := x * (2 - a * x)

/-- The error is squared; the order of the factors is respected. -/
theorem error {R : Type*} [Ring R] (a x : R) : 1 - a * step a x = (1 - a * x) ^ 2 := by
  unfold step; noncomm_ring

theorem error_walk {R : Type*} [Ring R] (a x : R) (n : ℕ) :
    1 - a * (step a)^[n] x = (1 - a * x) ^ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', error, ih, ← pow_mul, pow_succ]

/-- The claim `m11`. -/
theorem certificate :
    -- in every ring, commutative or not
    (∀ {R : Type*} [Ring R] (a x : R), 1 - a * step a x = (1 - a * x) ^ 2) ∧
    -- on the line: exactly which starts lead to `1/a`
    (∀ a : ℝ, a ≠ 0 → ∀ x : ℝ,
      Tendsto (fun n => (step a)^[n] x) atTop (𝓝 (1 / a)) ↔ |1 - a * x| < 1) ∧
    -- `a = 3` from 5: the error at the start, and the two steps
    ((1 - 3 * 5 : ℤ) = -14 ∧ step (3 : ℤ) 5 = -65 ∧ (1 - 3 * -65 : ℤ) = 4 * 7 ^ 2 ∧
      -65 ≡ 33 [ZMOD 7 ^ 2] ∧ 3 * 33 ≡ 1 [ZMOD 7 ^ 2] ∧ (3 * 33 : ℤ) = 2 * 49 + 1) ∧
    (step (3 : ℤ) (-65) = -12805 ∧ -12805 ≡ 1601 [ZMOD 7 ^ 4] ∧ (7 : ℤ) ^ 4 = 2401 ∧
      (3 * 1601 : ℤ) = 2 * 2401 + 1 ∧ 3 * 1601 ≡ 1 [ZMOD 7 ^ 4]) := by
  refine ⟨error, fun a ha x => ?_, ?_, ?_⟩
  · constructor
    · intro h
      by_contra k
      rw [not_lt] at k
      have t : Tendsto (fun n => |1 - a * (step a)^[n] x|) atTop (𝓝 0) := by
        have := ((h.const_mul a).const_sub 1).abs
        rwa [mul_one_div_cancel ha, sub_self, abs_zero] at this
      have := ge_of_tendsto' t (b := 1) fun n => by
        rw [error_walk, abs_pow]; exact one_le_pow₀ k
      linarith
    · intro h
      have t : Tendsto (fun n : ℕ => (1 - a * x) ^ 2 ^ n) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h).comp
          (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      have s := (t.const_sub 1).div_const a
      rw [sub_zero] at s
      refine s.congr fun n => ?_
      rw [← error_walk]
      field_simp
      ring
  · unfold step; decide
  · unfold step; decide

end Arche.Developments.WhatWasDropped.Claim11

import Arche.Developments.WhatWasDropped.Basic

set_option autoImplicit false

namespace Arche.Developments.WhatWasDropped.Claim5

/-!
Certificate for the claim `m5` of `dev.ana.deriv.newton.what-was-dropped`, stated at the end of the
section "Follow the tangent".
-/

open Polynomial

/-- The polynomial `x³ - 2x + 2`. -/
noncomputable def f : ℝ[X] := X ^ 3 - 2 * X + 2

theorem value (x : ℝ) : f.eval x = x ^ 3 - 2 * x + 2 := by simp [f]

theorem slope (x : ℝ) : f.derivative.eval x = 3 * x ^ 2 - 2 := by
  simp [f]; norm_num

/-- The claim `m5`. -/
theorem certificate :
    -- the values and slopes at 0 and at 1
    (f.eval 0 = 2 ∧ f.derivative.eval 0 = -2 ∧ f.eval 1 = 1 ∧ f.derivative.eval 1 = 1) ∧
    -- the walk goes to and fro, for ever
    (newton f 0 = 1 ∧ newton f 1 = 0) ∧
    (∀ n : ℕ, (newton f)^[2 * n] 0 = 0 ∧ (newton f)^[2 * n + 1] 0 = 1) ∧
    -- there is exactly one zero, and it lies between -1.78 and -1.76
    ∃ z : ℝ, (-1.78 < z ∧ z < -1.76) ∧ ∀ x : ℝ, f.eval x = 0 ↔ x = z := by
  have a : newton f 0 = 1 := by unfold newton; rw [value, slope]; norm_num
  have b : newton f 1 = 0 := by unfold newton; rw [value, slope]; norm_num
  have even (n : ℕ) : (newton f)^[2 * n] 0 = 0 := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed (by simp [a, b]) n
  refine ⟨by simp only [value, slope]; norm_num, ⟨a, b⟩,
    fun n => ⟨even n, by rw [Function.iterate_succ_apply', even, a]⟩, ?_⟩
  obtain ⟨z, ⟨h1, h2⟩, hz⟩ : (0 : ℝ) ∈ (fun x => f.eval x) '' Set.Ioo (-1.78) (-1.76) := by
    refine intermediate_value_Ioo (by norm_num) f.continuous.continuousOn ?_
    simp only [value]; norm_num
  refine ⟨z, ⟨h1, h2⟩, fun x => ⟨fun hx => ?_, fun e => e ▸ hz⟩⟩
  dsimp only at hz
  rw [value] at hx hz
  -- a zero is less than -1.7
  have low : x < -1.7 := by
    by_contra h
    rw [not_lt] at h
    rcases le_total 0 x with h0 | h0
    · nlinarith [mul_nonneg h0 (sq_nonneg (x - 0.8)), sq_nonneg (x - 0.8)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 h0), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (neg_nonneg.2 h0)) (neg_nonneg.2 h0)]
  -- and two such zeros are equal
  have e : (x - z) * (x ^ 2 + x * z + z ^ 2 - 2) = 0 := by linear_combination hx - hz
  rcases mul_eq_zero.1 e with e | e
  · linarith
  · norm_num at h2 low; nlinarith

end Arche.Developments.WhatWasDropped.Claim5

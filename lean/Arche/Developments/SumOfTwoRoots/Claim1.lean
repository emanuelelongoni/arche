import Arche.Developments.SumOfTwoRoots.Claim2
import Arche.Lessons.First.W7Extensions.SumOfRoots

set_option autoImplicit false

namespace Arche.Developments.SumOfTwoRoots.Claim1

/-!
Certificate for the claim `m1` of `dev.fld.extensions.algebraic-elements.sum-of-two-roots`, stated
in the opening. The number 35 comes from the dimension of `ℚ(a, b)`, as in the reading.
-/

open Polynomial IntermediateField
open Arche.Lessons.First.W7Extensions

/-- For these two polynomials `1 + ab` is not 0. Otherwise `b = -1/a`, and the equation of `b`
becomes `a⁷ = a⁶ + 1`. With `a⁵ = a + 1` this gives `a³ = a + 1`, then `a² = 0`, and so `a = 0`,
which is no root. -/
theorem denominator {a b : ℂ} (ha : a ^ 5 - a - 1 = 0) (hb : b ^ 7 + b + 1 = 0) :
    1 + a * b ≠ 0 := by
  intro h
  have ab : a * b = -1 := by linear_combination h
  have seventh : a ^ 7 - a ^ 6 - 1 = 0 := by
    have e : (a * b) ^ 7 + a ^ 6 * (a * b) + a ^ 7 = 0 := by linear_combination a ^ 7 * hb
    rw [ab] at e
    linear_combination e
  have third : a ^ 3 - a - 1 = 0 := by linear_combination seventh - (a ^ 2 - a) * ha
  have square : a ^ 2 = 0 := by linear_combination ha - (a ^ 2 + 1) * third
  have zero : a = 0 := pow_eq_zero_iff two_ne_zero |>.mp square
  simp [zero] at ha

/-- The claim `m1`. -/
theorem certificate :
    -- the two equations for `s = √2 + ∛3`
    (∃ r : ℝ, r = (3 : ℝ) ^ (1 / 3 : ℝ) ∧ r ^ 3 = 3 ∧ ∀ s : ℝ, s = √2 + r →
      (s - √2) ^ 3 = 3 ∧ s ^ 3 + 6 * s - 3 = √2 * (3 * s ^ 2 + 2) ∧
      s ^ 6 - 6 * s ^ 4 - 6 * s ^ 3 + 12 * s ^ 2 - 36 * s + 1 = 0) ∧
    -- the sum of a root of `X⁵ - X - 1` and a root of `X⁷ + X + 1`
    ∀ a b : ℂ, a ^ 5 - a - 1 = 0 → b ^ 7 + b + 1 = 0 →
      (∃ p : ℚ[X], p ≠ 0 ∧ p.natDegree ≤ 35 ∧ aeval (a + b) p = 0) ∧
      -- the denominator of the second number is never 0
      1 + a * b ≠ 0 ∧
      ∃ p : ℚ[X], p ≠ 0 ∧ p.natDegree ≤ 35 ∧ aeval ((a + b) / (1 + a * b)) p = 0 := by
  constructor
  · obtain ⟨-, cube, first, sixth, -⟩ := SumOfRoots.sum_of_roots
    refine ⟨_, rfl, cube, ?_⟩
    rintro s rfl
    exact ⟨by rw [add_sub_cancel_left, cube], first, sixth⟩
  · intro a b ha hb
    obtain ⟨-, -, least, -, -, equation⟩ := Claim2.certificate a b (X ^ 5 - X - 1 : ℚ[X])
      (X ^ 7 + X + 1) 5 7 (by compute_degree!) (by compute_degree!) (by norm_num) (by norm_num)
      (by simpa using ha) (by simpa using hb)
    obtain ⟨ma, mb⟩ := least.1
    exact ⟨equation _ (add_mem ma mb), denominator ha hb,
      equation _ (div_mem (add_mem ma mb) (add_mem (one_mem _) (mul_mem ma mb)))⟩

end Arche.Developments.SumOfTwoRoots.Claim1

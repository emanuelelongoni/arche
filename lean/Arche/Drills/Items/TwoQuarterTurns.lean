import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false

namespace Arche.Drills.Items.TwoQuarterTurns

/-!
Certificates for two drills of
`library/drills/dev.set.complex.field.two-quarter-turns.yaml`.

The arrow `(x, y)` is the complex number `x + y i`, and its length is the absolute value.
-/

open Complex

/-- A number has the length `r ≥ 0` if the squares of its coordinates have the sum `r²`. -/
theorem norm_eq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : z.re ^ 2 + z.im ^ 2 = r ^ 2) : ‖z‖ = r := by
  rw [Complex.norm_def, normSq_apply, ← pow_two, ← pow_two, h, Real.sqrt_sq hr]

/-- `find-the-factor`: `w (1 + 2i) = -4 + 2i` holds for `w = 2i` and for no other complex number, so
not for `-4 + i`, `-2i` or `-5`. The steps: `(-4, 2)` is twice `(-2, 1)`, and `(-2, 1)` is `i (1 +
2i)`, where multiplication by `i` carries every `(x, y)` to `(-y, x)`. The notes: `-4` and `1` are
the quotients of the coordinates, `-2i` gives `4 - 2i`, and `-5` is the difference. -/
theorem find_the_factor :
    (∀ w : ℂ, w * (1 + 2 * I) = -4 + 2 * I ↔ w = 2 * I) ∧
    (-4 + I) * (1 + 2 * I) ≠ -4 + 2 * I ∧ -2 * I * (1 + 2 * I) ≠ -4 + 2 * I ∧
    -5 * (1 + 2 * I) ≠ -4 + 2 * I ∧
    (-4 + 2 * I = 2 * (-2 + I) ∧ I * (1 + 2 * I) = -2 + I ∧
      (∀ x y : ℝ, I * (⟨x, y⟩ : ℂ) = ⟨-y, x⟩) ∧ 2 * I * (1 + 2 * I) = 2 * I - 4) ∧
    ((-4 + 2 * I).re / (1 + 2 * I).re = -4 ∧ (-4 + 2 * I).im / (1 + 2 * I).im = 1) ∧
    -2 * I * (1 + 2 * I) = 4 - 2 * I ∧ (-4 + 2 * I) - (1 + 2 * I) = -5 := by
  refine ⟨fun w => ⟨fun h => ?_, ?_⟩, ?_, ?_, ?_, ⟨?_, ?_, fun x y => ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · have h0 : (1 + 2 * I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
    refine mul_right_cancel₀ h0 (h.trans ?_)
    linear_combination (-4 : ℂ) * I_sq
  · rintro rfl
    linear_combination (4 : ℂ) * I_sq
  · intro h
    have := congrArg re h
    norm_num at this
  · intro h
    have := congrArg re h
    norm_num at this
  · intro h
    have := congrArg re h
    norm_num at this
  · ring
  · linear_combination (2 : ℂ) * I_sq
  · apply Complex.ext <;> simp
  · linear_combination (4 : ℂ) * I_sq
  · norm_num
  · norm_num
  · linear_combination (-4 : ℂ) * I_sq
  · ring

/-- `length-of-a-power`: the three lengths are `125`, `32` and `1`. Also proved: lengths are
multiplied, `3 + 4i` has the length `5`, `1 + i` the length `√2` with `(√2)¹⁰ = 2⁵ = 32`, and `2 +
i` and `1 - 2i` both have the length `√5`. -/
theorem length_of_a_power :
    ‖(3 + 4 * I) ^ 3‖ = 125 ∧ ‖(1 + I) ^ 10‖ = 32 ∧ ‖(2 + I) ^ 2 / (1 - 2 * I) ^ 2‖ = 1 ∧
    (∀ z w : ℂ, ‖z * w‖ = ‖z‖ * ‖w‖) ∧ ‖3 + 4 * I‖ = 5 ∧ ((5 : ℝ) ^ 3 = 125) ∧
    ‖1 + I‖ = √2 ∧ (√2 ^ 10 = 2 ^ 5 ∧ (2 : ℝ) ^ 5 = 32) ∧ ‖2 + I‖ = √5 ∧ ‖1 - 2 * I‖ = √5 := by
  have h1 : ‖3 + 4 * I‖ = 5 := norm_eq (by norm_num) (by norm_num)
  have h2 : ‖1 + I‖ = √2 := norm_eq (by positivity) (by norm_num)
  have h3 : ‖2 + I‖ = √5 := norm_eq (by positivity) (by norm_num)
  have h4 : ‖1 - 2 * I‖ = √5 := norm_eq (by positivity) (by norm_num)
  have h5 : √2 ^ 10 = 2 ^ 5 := by
    rw [show 10 = 2 * 5 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
  refine ⟨?_, ?_, ?_, norm_mul, h1, by norm_num, h2, ⟨h5, by norm_num⟩, h3, h4⟩
  · rw [norm_pow, h1]; norm_num
  · rw [norm_pow, h2, h5]; norm_num
  · rw [norm_div, norm_pow, norm_pow, h3, h4]
    exact div_self (by positivity)

end Arche.Drills.Items.TwoQuarterTurns

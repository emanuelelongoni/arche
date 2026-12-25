import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Arche.Developments.WhenIIsAdmitted.Claim6

/-!
Certificate for the claim `m6` of `dev.nt.whole.gaussian-table.when-i-is-admitted`, stated in the
problem "A formula for π from two sums of squares".

Quotients are taken in the complex numbers; a Gaussian integer `u` is read there as `(u : ℂ)`.
Machin's formula itself is in Mathlib. The bound `0.19 < arctan (1/5)` is taken from it and from
`3.14 < π`.
-/

open Real

/-- The number `i` as a Gaussian integer. -/
def i : GaussianInt := ⟨0, 1⟩

/-- The units among the Gaussian integers. -/
lemma units {u : GaussianInt} (h : IsUnit u) : u = 1 ∨ u = -1 ∨ u = i ∨ u = -i := by
  have h := (Zsqrtd.norm_eq_one_iff' (by norm_num) u).mpr h
  obtain ⟨a, b⟩ := u
  rw [Zsqrtd.norm_def] at h
  dsimp only at h
  have a1 : a ≤ 1 := by nlinarith [mul_self_nonneg b]
  have a2 : -1 ≤ a := by nlinarith [mul_self_nonneg b]
  have b1 : b ≤ 1 := by nlinarith [mul_self_nonneg a]
  have b2 : -1 ≤ b := by nlinarith [mul_self_nonneg a]
  interval_cases a <;> interval_cases b <;> first | omega | decide

lemma machin : π / 4 = 4 * arctan (1 / 5) - arctan (1 / 239) := by
  rw [one_div, one_div, four_mul_arctan_inv_5_sub_arctan_inv_239]

/-- For a positive number the arctangent is positive and smaller than the number. -/
lemma arctan_bounds {x : ℝ} (h : 0 < x) : 0 < arctan x ∧ arctan x < x := by
  have p : 0 < arctan x := arctan_pos.mpr h
  exact ⟨p, by simpa [tan_arctan] using lt_tan p (arctan_lt_pi_div_two x)⟩

/-- The claim `m6`. -/
theorem certificate :
    -- the two equations
    ((5 : ℕ) ^ 2 + 1 = 2 * 13 ∧ (239 : ℕ) ^ 2 + 1 = 2 * 13 ^ 4) ∧
    -- the factorisation of `5 + i`
    5 + i = (1 + i) * (3 - 2 * i) ∧
    -- `239 + i` is a unit times `(1 + i)(3 - 2i)^4`
    (∃ u : GaussianInt, IsUnit u ∧ 239 + i = u * ((1 + i) * (3 - 2 * i) ^ 4)) ∧
    -- and not a unit times `(1 + i)(3 + 2i)^4`
    (¬ ∃ u : GaussianInt, IsUnit u ∧ 239 + i = u * ((1 + i) * (3 + 2 * i) ^ 4)) ∧
    -- the quotient of `239 + i` by `3 - 2i`
    (239 + Complex.I) / (3 - 2 * Complex.I) = 55 + 37 * Complex.I ∧
    -- `(5 + i)^4 / (239 + i)` is a unit times `2(1 + i)`
    (∃ u : GaussianInt, IsUnit u ∧
      (5 + Complex.I) ^ 4 / (239 + Complex.I) = (u : ℂ) * (2 * (1 + Complex.I))) ∧
    -- the bounds of the two angles
    (0.19 < arctan (1 / 5) ∧ arctan (1 / 5) < 0.2) ∧
    (0 < arctan (1 / 239) ∧ arctan (1 / 239) < 0.005) ∧
    -- Machin's formula
    π / 4 = 4 * arctan (1 / 5) - arctan (1 / 239) := by
  have I2 := Complex.I_sq
  have c1 : (3 - 2 * Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have c2 : (239 + Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have a := arctan_bounds (x := 1 / 5) (by norm_num)
  have b := arctan_bounds (x := 1 / 239) (by norm_num)
  refine ⟨by norm_num, by decide, ⟨i, .of_mul_eq_one (-i) (by decide), by decide⟩, ?_, ?_,
    ⟨1, isUnit_one, ?_⟩, ⟨?_, ?_⟩, ⟨b.1, ?_⟩, machin⟩
  · rintro ⟨u, hu, e⟩
    rcases units hu with rfl | rfl | rfl | rfl <;> revert e <;> decide
  · rw [div_eq_iff c1]; linear_combination 74 * I2
  · rw [div_eq_iff c2, GaussianInt.toComplex_one]
    linear_combination (Complex.I ^ 2 + 20 * Complex.I + 147) * I2
  · linarith [machin, pi_gt_d2, b.1]
  · linarith [a.2]
  · linarith [b.2]

end Arche.Developments.WhenIIsAdmitted.Claim6

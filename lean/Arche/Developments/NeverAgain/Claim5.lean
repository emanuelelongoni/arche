import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.NeverAgain.Claim5

/-!
Certificate for the claim `m5` of `dev.ring.gauss.directions.never-again`, the section
"Triangles that can be multiplied".
-/

open Complex

/-- The claim `m5`. -/
theorem certificate :
    (∀ u v x y : ℚ, u ^ 2 + v ^ 2 = 1 → x ^ 2 + y ^ 2 = 1 →
      ∃ p q : ℚ, ((u + v * I) * (x + y * I) : ℂ) = p + q * I ∧ p ^ 2 + q ^ 2 = 1) ∧
    ((3 + 4 * I) * (5 + 12 * I) = -33 + 56 * I ∧ 33 ^ 2 + 56 ^ 2 = 65 ^ 2) ∧
    (3 + 4 * I) ^ 2 = -7 + 24 * I ∧
    (3 + 4 * I) * (4 + 3 * I) = 25 * I ∧
    (2 + I) / (2 - I) = (3 + 4 * I) / 5 := by
  refine ⟨fun u v x y h k => ⟨u * x - v * y, u * y + v * x, ?_, ?_⟩, ⟨?_, by norm_num⟩, ?_, ?_, ?_⟩
  · push_cast; linear_combination (v * y : ℂ) * I_sq
  · linear_combination (x ^ 2 + y ^ 2) * h + k
  · linear_combination 48 * I_sq
  · linear_combination 16 * I_sq
  · linear_combination 12 * I_sq
  · have : (2 - I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
    rw [div_eq_div_iff this (by norm_num)]
    linear_combination 4 * I_sq

end Arche.Developments.NeverAgain.Claim5

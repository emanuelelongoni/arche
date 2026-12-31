import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Arche.Developments.MissingBorder.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.line.supremum.the-missing-border`, stated in the opening, on sheets of paper.
-/

/-- The claim `m1`. -/
theorem certificate :
    -- the sheet of A4 paper and its half
    ((297 / 210 : ℝ) = 99 / 70 ∧ (210 / (297 / 2) : ℝ) = 140 / 99 ∧
      (99 / 70 : ℝ) ^ 2 > 2 ∧ (2 : ℝ) > (140 / 99) ^ 2) ∧
    -- half a sheet of `p` by `q` has the sides `q` and `p/2`; `q` is the longer one, and the ratio
    -- `r = p/q` has become `2/r`
    (∀ p q : ℝ, 0 < q → q < p → p < 2 * q → 0 < p / 2 ∧ p / 2 < q ∧ q / (p / 2) = 2 / (p / q)) ∧
    -- the numbers `r` and `2/r` are equal only on the border, and otherwise on different sides of it.
    -- (For `1 ≤ r ≤ 2` the number `2/r` is the ratio of the long side of the half to its short side.)
    (∀ r : ℝ, 0 < r →
      (r = 2 / r ↔ r ^ 2 = 2) ∧ (r ^ 2 > 2 ↔ (2 / r) ^ 2 < 2) ∧ (r ^ 2 < 2 ↔ (2 / r) ^ 2 > 2)) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro p q hq h1 h2
    have hp : 0 < p := hq.trans h1
    exact ⟨by linarith, by linarith, by field_simp⟩
  · intro r hr
    have p : 0 < r ^ 2 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [eq_div_iff hr.ne', sq]
    · rw [div_pow, div_lt_iff₀ p]
      constructor <;> intro h <;> linarith
    · rw [gt_iff_lt, div_pow, lt_div_iff₀ p]
      constructor <;> intro h <;> linarith

end Arche.Developments.MissingBorder.Claim1

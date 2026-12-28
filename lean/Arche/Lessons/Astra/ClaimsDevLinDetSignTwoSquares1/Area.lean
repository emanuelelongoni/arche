import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace Arche.Lessons.Astra.ClaimsDevLinDetSignTwoSquares1.Area

def D (v w : ℝ × ℝ) : ℝ := v.1 * w.2 - v.2 * w.1

lemma noCancellation (x y : ℝ) :
    |x| + |y| = |x + y| ↔ ¬ (x < 0 ∧ 0 < y ∨ y < 0 ∧ 0 < x) := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    rcases le_total 0 (x+y) with hs|hs <;>
    simp only [abs_of_nonneg, abs_of_nonpos, *] <;> grind

theorem certificate (v w w' : ℝ × ℝ) (_hv : v ≠ 0) :
    |D v w| + |D v w'| = |D v (w + w')| ↔
      ¬ (D v w < 0 ∧ 0 < D v w' ∨ D v w' < 0 ∧ 0 < D v w) := by
  have add : D v (w + w') = D v w + D v w' := by
    simp only [D, Prod.snd_add, Prod.fst_add, mul_add]
    ring
  rw [add, noCancellation]

example : D (1,0) (0,-1) = -1 ∧ D (1,0) (3,0) = 0 := by simp [D]

end Arche.Lessons.Astra.ClaimsDevLinDetSignTwoSquares1.Area

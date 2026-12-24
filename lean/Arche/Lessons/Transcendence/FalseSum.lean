import Mathlib
import Arche.Lessons.Transcendence.Values

namespace Arche.Lessons.Transcendence.FalseSum
open Real

/-- nt.transc.false-sum.witness. Both operations can give one, whereas
translation and nonzero scaling by algebraic numbers preserve transcendence. -/
theorem witness :
    Transcendental ℚ π ∧ Transcendental ℚ (1-π) ∧ Transcendental ℚ (1/π) ∧
    π + (1-π) = 1 ∧ π * (1/π) = 1 ∧ IsAlgebraic ℚ (1:ℝ) ∧
    ∀ x y : ℝ, Transcendental ℚ x → IsAlgebraic ℚ y →
      Transcendental ℚ (x+y) ∧ (y ≠ 0 → Transcendental ℚ (x*y)) := by
  have hp := Values.piTrans
  have hs : Transcendental ℚ (1-π) := by
    intro h
    exact hp (by simpa using isAlgebraic_one.sub h)
  have hi : Transcendental ℚ (1/π) := by
    intro h
    exact hp (by simpa using h.inv)
  refine ⟨hp,hs,hi,by ring,by field_simp [pi_ne_zero],isAlgebraic_one,?_⟩
  intro x y hx hy
  constructor
  · intro h
    exact hx (by simpa using h.sub hy)
  · intro hn h
    exact hx (by simpa [mul_assoc,hn] using h.mul hy.inv)

end Arche.Lessons.Transcendence.FalseSum

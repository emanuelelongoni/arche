import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
The theorem of Pythagoras, by expanding the square. The bracket `br v w` is linear in the first
argument, as in the prose.
-/

namespace Arche.Lessons.First.L2Nearest.Pythagoras

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- The inner product of the prose, linear in the first argument. -/
def br (𝕜 : Type*) {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (v w : V) : 𝕜 := inner 𝕜 w v

/-- The square of the length is the bracket of a vector with itself. -/
theorem square (v : V) : br 𝕜 v v = ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
  simp [br, inner_self_eq_norm_sq_to_K]

/-- Certifies `lin.rail.pythagoras.proof`. -/
theorem pythagoras (v w : V) (h : br 𝕜 v w = 0) : ‖v + w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have h' : br 𝕜 w v = 0 := by
    have h' := congrArg (starRingEnd 𝕜) h
    rwa [br, inner_conj_symm, map_zero] at h'
  have expand : br 𝕜 (v + w) (v + w) = br 𝕜 v v + br 𝕜 v w + br 𝕜 w v + br 𝕜 w w := by
    simp only [br, inner_add_left, inner_add_right]
    ring
  rw [h, h', square, square, square] at expand
  have : ((‖v + w‖ ^ 2 : ℝ) : 𝕜) = ((‖v‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : 𝕜) := by
    rw [expand]; push_cast; ring
  exact RCLike.ofReal_injective this

end Arche.Lessons.First.L2Nearest.Pythagoras

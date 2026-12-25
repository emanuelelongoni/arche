import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.PercentsAdd.Claim1

/-!
Certificate for the claim `m1` of `dev.ana.linearise.determinant.percents-add`, stated in the opening
and in the section "Percents add".
-/

/-- The claim `m1`. -/
theorem certificate :
    (1.01 * 1.02 : ℝ) = 1.0302 ∧
    ∀ a b c d t : ℝ, (1 + t • !![a, b; c, d]).det = 1 + t * (a + d) + t ^ 2 * (a * d - b * c) := by
  refine ⟨by norm_num, fun a b c d t => ?_⟩
  rw [Matrix.det_fin_two]
  simp
  ring

end Arche.Developments.PercentsAdd.Claim1

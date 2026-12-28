import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

namespace Arche.Developments.NoSolution.Claim5

/-!
Certificate for the claim `m5` of `dev.lin.systems.obstruction.no-solution`, stated in the section
"Why a field?".
-/

/-- The claim `m5`. All numbers are integers. -/
theorem certificate :
    -- `2x = 1` has no integer solution
    (¬ ∃ x : ℤ, 2 * x = 1) ∧
    -- the only `y` with `2y = 0` is `0`, and for it `y` times `1` is `0`
    (∀ y : ℤ, 2 * y = 0 ↔ y = 0) ∧ (∀ y : ℤ, 2 * y = 0 → y * 1 = 0) ∧
    -- `1` is not a multiple of `2`
    (¬ ∃ c : ℤ, 1 = c * 2) ∧
    -- and yet `2` and `1` are not independent
    (1 * 2 - 2 * 1 = (0 : ℤ) ∧ ¬ LinearIndependent ℤ ![(2 : ℤ), 1]) := by
  refine ⟨by rintro ⟨x, h⟩; omega, fun y => by omega, fun y h => by omega,
    by rintro ⟨c, h⟩; omega, by norm_num, fun h => ?_⟩
  have := LinearIndependent.pair_iff.1 h 1 (-2) (by norm_num)
  exact one_ne_zero this.1

end Arche.Developments.NoSolution.Claim5

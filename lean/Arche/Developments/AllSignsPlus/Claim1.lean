import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.AllSignsPlus.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.det.permanent.all-signs-plus`, stated in the opening
and in the section "A sum without signs".
-/

/-- The table of the opening. The rows are Ada, Ben and Cleo, the columns are the three tasks. -/
def table : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 0; 1, 1, 1; 0, 1, 1]

/-- The claim `m1`. A permutation `σ` gives the task `j` to the person `σ j`. -/
theorem certificate :
    -- exactly three permutations have the product 1, and all others have the product 0
    (Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => ∏ j, table (σ j) j = 1).card = 3 ∧
    (∀ σ : Equiv.Perm (Fin 3), ∏ j, table (σ j) j = 1 ∨ ∏ j, table (σ j) j = 0) ∧
    -- they are the identity and the exchanges of the first two and of the last two
    (∀ σ : Equiv.Perm (Fin 3), ∏ j, table (σ j) j = 1 ↔
      σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2) ∧
    -- the permanent and the determinant
    table.permanent = 3 ∧ table.det = -1 := by
  refine ⟨by decide, by decide, by decide, by unfold Matrix.permanent; decide, ?_⟩
  rw [Matrix.det_apply]
  decide

end Arche.Developments.AllSignsPlus.Claim1

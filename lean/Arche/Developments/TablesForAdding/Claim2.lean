import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Arche.Developments.TablesForAdding.Claim2

open TensorProduct

/-!
Certificate for the claim `m2` of `dev.lin.tensors.rank.tables-for-adding`, stated in the section
"The least number".

`e K n i` is the usual basis vector of `K ^ n`, with `Fin n` counting from 0: the vectors
`e1, e2, e3` of the text are `e K 3 0`, `e K 3 1`, `e K 3 2`.
-/

/-- The usual basis vector number `i` of `K ^ n`: it has 1 at the place `i` and 0 elsewhere. -/
def e (K : Type*) [Field K] (n : ℕ) (i : Fin n) : Fin n → K := Pi.single i 1

/-- The claim `m2`. -/
theorem certificate (K : Type*) [Field K] :
    -- the third row is twice the second minus the first
    ((![7, 8, 9] : Fin 3 → K) = (2 : K) • ![4, 5, 6] - ![1, 2, 3]) ∧
    -- the table with the rows (1,2,3), (4,5,6), (7,8,9) with two products
    (e K 3 0 ⊗ₜ[K] (![1, 2, 3] : Fin 3 → K) + e K 3 1 ⊗ₜ[K] (![4, 5, 6] : Fin 3 → K) +
        e K 3 2 ⊗ₜ[K] (![7, 8, 9] : Fin 3 → K) =
      (e K 3 0 - e K 3 2) ⊗ₜ[K] (![1, 2, 3] : Fin 3 → K) +
        (e K 3 1 + (2 : K) • e K 3 2) ⊗ₜ[K] (![4, 5, 6] : Fin 3 → K)) ∧
    -- two shortest sums of the same tensor
    (e K 2 0 ⊗ₜ[K] e K 2 0 + e K 2 1 ⊗ₜ[K] e K 2 1 =
      e K 2 0 ⊗ₜ[K] (e K 2 0 - e K 2 1) +
        (e K 2 0 + e K 2 1) ⊗ₜ[K] e K 2 1) ∧
    -- a sum of three products with a dependent list on the left, for all vectors
    (∀ (V W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      (a₁ a₂ : V) (b₁ b₂ b₃ : W),
      a₁ ⊗ₜ[K] b₁ + a₂ ⊗ₜ[K] b₂ + (a₁ + a₂) ⊗ₜ[K] b₃ =
        a₁ ⊗ₜ[K] (b₁ + b₃) + a₂ ⊗ₜ[K] (b₂ + b₃)) := by
  have h : (![7, 8, 9] : Fin 3 → K) = (2 : K) • ![4, 5, 6] - ![1, 2, 3] := by
    ext i
    fin_cases i <;> simp <;> norm_num
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [h]
    simp only [tmul_sub, sub_tmul, add_tmul, tmul_smul, smul_tmul']
    abel
  · simp only [tmul_sub, add_tmul]
    abel
  · intro V W _ _ _ _ a₁ a₂ b₁ b₂ b₃
    simp only [tmul_add, add_tmul]
    abel

end Arche.Developments.TablesForAdding.Claim2

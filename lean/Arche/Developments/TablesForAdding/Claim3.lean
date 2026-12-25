import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false

namespace Arche.Developments.TablesForAdding.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.tensors.rank.tables-for-adding`, stated in the section
"Three factors".

Everything is proved over an arbitrary ring, commutative or not. `Fin 2` counts from 0, so the
entry `a₁₂` of the text is `A 0 1`.
-/

/-- The seven products of Strassen, in the order of the text. -/
def strassen {R : Type*} [Ring R] (A B : Matrix (Fin 2) (Fin 2) R) : Fin 7 → R :=
  ![(A 0 0 + A 1 1) * (B 0 0 + B 1 1),
    (A 1 0 + A 1 1) * B 0 0,
    A 0 0 * (B 0 1 - B 1 1),
    A 1 1 * (B 1 0 - B 0 0),
    (A 0 0 + A 0 1) * B 1 1,
    (A 1 0 - A 0 0) * (B 0 0 + B 0 1),
    (A 0 1 - A 1 1) * (B 1 0 + B 1 1)]

/-- The coefficients with which the seven products give the entry in row `i` and column `j`. -/
def coeff : Fin 2 → Fin 2 → Fin 7 → ℤ :=
  ![![![1, 0, 0, 1, -1, 0, 1], ![0, 0, 1, 0, 1, 0, 0]],
    ![![0, 1, 0, 1, 0, 0, 0], ![1, -1, 1, 0, 0, 1, 0]]]

/-- The claim `m3`. -/
theorem certificate :
    -- three products for the multiplication of complex numbers
    (∀ (R : Type*) [Ring R] (a b c d : R),
      let p₁ := a * c
      let p₂ := b * d
      let p₃ := (a + b) * (c + d)
      a * c - b * d = p₁ - p₂ ∧ a * d + b * c = p₃ - p₁ - p₂) ∧
    -- the coefficients are 0, 1 or -1, and do not depend on the ring or on the matrices
    (∀ i j k, coeff i j k = 0 ∨ coeff i j k = 1 ∨ coeff i j k = -1) ∧
    -- the entries of the product of two matrices are these combinations of the seven products
    (∀ (R : Type*) [Ring R] (A B : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2),
      (A * B) i j = ∑ k, coeff i j k • strassen A B k) ∧
    -- the example of the text: the upper right entry is the third product plus the fifth
    (∀ (R : Type*) [Ring R] (A B : Matrix (Fin 2) (Fin 2) R),
      A 0 0 * B 0 1 + A 0 1 * B 1 1 = strassen A B 2 + strassen A B 4) := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · intro R _ a b c d
    refine ⟨rfl, ?_⟩
    noncomm_ring
  · intro R _ A B i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, coeff, strassen] <;> noncomm_ring
  · intro R _ A B
    simp only [strassen, Matrix.cons_val]
    noncomm_ring

end Arche.Developments.TablesForAdding.Claim3

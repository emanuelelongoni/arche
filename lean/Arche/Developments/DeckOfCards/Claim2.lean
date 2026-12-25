import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.DeckOfCards.Claim2

open Matrix Module

/-!
Certificate for the claim `m2` of `dev.lin.invariant.blocks.deck-of-cards`, the example in the
section "Zeros in the matrix".
-/

/-- The eigenvalues of `(4 1 a; 2 3 b; 0 0 6)` are `2`, `5` and `6`, whatever `a` and `b` are. -/
theorem eigenvalues (a b μ : ℝ) :
    End.HasEigenvalue (mulVecLin !![4, 1, a; 2, 3, b; 0, 0, 6]) μ ↔ μ = 2 ∨ μ = 5 ∨ μ = 6 := by
  have hdet : (!![4, 1, a; 2, 3, b; 0, 0, 6] : Matrix (Fin 3) (Fin 3) ℝ).charpoly.eval μ =
      (μ - 2) * ((μ - 5) * (μ - 6)) := by
    rw [eval_charpoly, det_fin_three]
    simp
    ring
  rw [End.hasEigenvalue_iff_isRoot_charpoly, charpoly_mulVecLin, Polynomial.IsRoot.def, hdet,
    mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The claim `m2`: first the matrix of the page, then any real numbers in place of `7`
and `9`. -/
theorem certificate :
    (∀ μ : ℝ, End.HasEigenvalue (mulVecLin !![4, 1, 7; 2, 3, 9; 0, 0, 6]) μ ↔
      μ = 2 ∨ μ = 5 ∨ μ = 6) ∧
    (∀ a b μ : ℝ, End.HasEigenvalue (mulVecLin !![4, 1, a; 2, 3, b; 0, 0, 6]) μ ↔
      μ = 2 ∨ μ = 5 ∨ μ = 6) :=
  ⟨eigenvalues 7 9, eigenvalues⟩

end Arche.Developments.DeckOfCards.Claim2

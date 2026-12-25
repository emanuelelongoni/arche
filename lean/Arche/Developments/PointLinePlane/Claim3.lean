import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.PointLinePlane.Claim3

open Polynomial

/-!
Certificate for the claim `m3` of `dev.lin.invariant.flag.point-line-plane`, the example in the
section "One step at a time".
-/

/-- The matrix of the example. -/
def B : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; -1, 1]

/-- The claim `m3`: the characteristic polynomial is `(t - 2)^2`, and the vectors `(1, -1)` and
`(0, 1)` are a basis in which the operator `v ↦ B v` has the matrix `(2 1; 0 2)`. -/
theorem certificate :
    B.charpoly = (X - C 2) ^ 2 ∧
    ∃ b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ), b 0 = ![1, -1] ∧ b 1 = ![0, 1] ∧
      LinearMap.toMatrix b b (Matrix.toLin' B) = !![2, 1; 0, 2] := by
  constructor
  · simp only [Matrix.charpoly, Matrix.charmatrix, B, Matrix.det_fin_two]
    simp
    have h3 : (C 3 : ℝ[X]) = 3 := rfl
    have h2 : (C 2 : ℝ[X]) = 2 := rfl
    rw [h3, h2]
    ring
  · have hli : LinearIndependent ℝ ![(![1, -1] : Fin 2 → ℝ), ![0, 1]] := by
      rw [LinearIndependent.pair_iff]
      intro s t h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      exact ⟨h0, by simpa [h0] using h1⟩
    let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hb0 : b 0 = ![1, -1] := by simp [b]
    have hb1 : b 1 = ![0, 1] := by simp [b]
    refine ⟨b, hb0, hb1, ?_⟩
    apply (Matrix.toLin b b).injective
    rw [Matrix.toLin_toMatrix]
    refine b.ext fun j => ?_
    rw [Matrix.toLin_self]
    fin_cases j <;> ext i <;> fin_cases i <;>
      simp [Fin.sum_univ_two, hb0, hb1, B, Matrix.mulVec, dotProduct] <;> norm_num

end Arche.Developments.PointLinePlane.Claim3

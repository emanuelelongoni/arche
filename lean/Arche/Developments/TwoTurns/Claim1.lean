import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TwoTurns.Claim1

open Matrix

/-!
Certificate for the claim `m1` of `dev.lin.spectral.orthogonal.two-turns`: the two quarter turns of
the opening, and the third of a turn that they make together.
-/

/-- The matrix of the quarter turn about the vertical axis, `(x, y, z) ↦ (-y, x, z)`. -/
def Z : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 1]

/-- The matrix of the quarter turn about the first axis, `(x, y, z) ↦ (x, -z, y)`. -/
def X : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, -1; 0, 1, 0]

/-- The matrix of the map `(x, y, z) ↦ (-y, -z, x)`. -/
def C : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 0, 0, -1; 1, 0, 0]

/-- The claim `m1`. -/
theorem certificate :
    -- the three matrices belong to the three maps
    (∀ x y z : ℝ, Z *ᵥ ![x, y, z] = ![-y, x, z]) ∧
    (∀ x y z : ℝ, X *ᵥ ![x, y, z] = ![x, -z, y]) ∧
    (∀ x y z : ℝ, C *ᵥ ![x, y, z] = ![-y, -z, x]) ∧
    -- `Z` and `X` are orthogonal with determinant 1
    Z ∈ specialOrthogonalGroup (Fin 3) ℝ ∧ X ∈ specialOrthogonalGroup (Fin 3) ℝ ∧
    -- first `Z` and then `X` is `C`
    (∀ v, X *ᵥ (Z *ᵥ v) = C *ᵥ v) ∧
    -- three times `C` is the identity, and `C` is not
    (∀ v, C *ᵥ (C *ᵥ (C *ᵥ v)) = v) ∧ C ≠ 1 ∧
    -- the trace, and the vectors that stay in their place
    C.trace = 0 ∧
    (∀ v, C *ᵥ v = v ↔ ∃ c : ℝ, v = c • ![1, -1, 1]) := by
  have hXZ : X * Z = C := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Z, C, Matrix.mul_apply, Fin.sum_univ_three]
  have hC : ∀ v : Fin 3 → ℝ, C *ᵥ v = ![-v 1, -v 2, v 0] := by
    intro v; ext i; fin_cases i <;> simp [C, mulVec, dotProduct, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    ext i; fin_cases i <;> simp [Z, mulVec, dotProduct, Fin.sum_univ_three]
  · intro x y z
    ext i; fin_cases i <;> simp [X, mulVec, dotProduct, Fin.sum_univ_three]
  · intro x y z
    rw [hC]; simp
  · rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Z, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Z, det_fin_three]
  · rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [X, det_fin_three]
  · intro v
    rw [mulVec_mulVec, hXZ]
  · intro v
    simp only [hC]
    ext i; fin_cases i <;> simp
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [C] at this
  · simp [C, trace_fin_three]
  · intro v
    rw [hC]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      refine ⟨v 0, ?_⟩
      ext i; fin_cases i <;> simp <;> linarith
    · rintro ⟨c, rfl⟩
      ext i; fin_cases i <;> simp

end Arche.Developments.TwoTurns.Claim1

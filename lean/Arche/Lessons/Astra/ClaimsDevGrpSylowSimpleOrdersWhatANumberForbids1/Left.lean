import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.Group.Equiv.Defs

namespace Arche.Lessons.Astra.ClaimsDevGrpSylowSimpleOrdersWhatANumberForbids1.Left

theorem m1 {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G) :
    let σ : Equiv.Perm G := Equiv.mulLeft g
    (∀ x, σ x = g * x) ∧
    (σ.permMatrix ℤ).det = (Equiv.Perm.sign σ : ℤ) ∧
    (σ.permMatrix ℤ).transpose.det = (Equiv.Perm.sign σ : ℤ) := by
  intro σ
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · simp only [Matrix.det_permutation, Int.cast_id]
  · rw [Matrix.det_transpose]
    simp only [Matrix.det_permutation, Int.cast_id]

end Arche.Lessons.Astra.ClaimsDevGrpSylowSimpleOrdersWhatANumberForbids1.Left

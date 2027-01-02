import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLinBasesMatrixTwoTables1.Turn

open Matrix

def T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun v := (-v.2, v.1)
  map_add' v w := by ext <;> simp [add_comm]
  map_smul' c v := by ext <;> simp

example : T (1,0) = (0,1) := by change (-(0:ℝ),(1:ℝ)) = _; simp

theorem certificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (ℝ × ℝ)) :
    (∀ x y, T (x,y) = (-y,x)) ∧
    ¬ (LinearMap.toMatrix b b T).IsDiag ∧ (LinearMap.toMatrix b b T)^2 = -1 := by
  have r : T.comp T = -LinearMap.id := by
    ext
    all_goals simp [T]
  let A := LinearMap.toMatrix b b T
  have sq : A^2 = -1 := by
    unfold A
    rw [sq, ← LinearMap.toMatrix_comp b b b, r, map_neg, LinearMap.toMatrix_id]
  refine ⟨fun _ _ => rfl, ?_, sq⟩
  intro diag
  obtain ⟨i⟩ := b.index_nonempty
  have h : (A^2) i i = -1 := by rw [sq]; simp
  rw [pow_two, Matrix.mul_apply, Finset.sum_eq_single i] at h
  · nlinarith [sq_nonneg (A i i)]
  · intro j _ hn
    exact mul_eq_zero_of_right _ (diag hn)
  · simp

end Arche.Lessons.Astra.ClaimsDevLinBasesMatrixTwoTables1.Turn

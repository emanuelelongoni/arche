import Mathlib

namespace Arche.Lessons.CertFour.LinBasics.NonAbelian

open Matrix

variable {F : Type*} [Field F]

/-- `E_{ij}(1) = I + e_{ij}`, as an element of `GL_n(F)`: its determinant is 1. -/
def E {n : ℕ} (i j : Fin n) (h : i ≠ j) : GL (Fin n) F :=
  GeneralLinearGroup.mkOfDetNeZero (1 + single i j 1) (by
    rw [show (1 + single i j 1 : Matrix (Fin n) (Fin n) F) = transvection i j 1 from rfl,
      det_transvection_of_ne i j h]
    exact one_ne_zero)

/-- grp.linear.gl-non-abelian.proof-two-transvections.

`GL_1(F)` is abelian, and is `F^*` through its single entry. For `n ≥ 2` the two elementary
transvections in the top left corner of `GL_n(F)` do not commute, whatever the field. -/
theorem nonAbelian (F : Type*) [Field F] :
    (∀ A B : GL (Fin 1) F, A * B = B * A) ∧
    (∃ e : GL (Fin 1) F ≃* Fˣ, ∀ A, (e A : F) = A.val 0 0) ∧
    ∀ (n : ℕ) (h : 2 ≤ n),
      let i : Fin n := ⟨0, by omega⟩
      let j : Fin n := ⟨1, by omega⟩
      have ij : i ≠ j := by simp [i, j]
      (E i j ij : GL (Fin n) F).val = 1 + single i j 1 ∧
      (E j i ij.symm : GL (Fin n) F).val = 1 + single j i 1 ∧
      (E i j ij : GL (Fin n) F) * E j i ij.symm ≠ E j i ij.symm * E i j ij := by
  have entry : ∀ A B : GL (Fin 1) F, (A * B).val 0 0 = A.val 0 0 * B.val 0 0 := by
    intro A B
    exact (Matrix.mul_apply (M := A.val) (N := B.val)).trans (Fin.sum_univ_one _)
  refine ⟨?_, ?_, ?_⟩
  · intro A B
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    exact (entry A B).trans ((mul_comm _ _).trans (entry B A).symm)
  · let f : GL (Fin 1) F →* Fˣ := GeneralLinearGroup.det
    have val : ∀ A, (f A : F) = A.val 0 0 := fun A => det_fin_one A.val
    refine ⟨MulEquiv.ofBijective f ⟨?_, GeneralLinearGroup.det_surjective⟩, val⟩
    intro A B h
    ext a b
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
    have := congrArg Units.val h
    rwa [val, val] at this
  · intro n h i j ij
    refine ⟨rfl, rfl, fun eq => ?_⟩
    -- the two products
    have ul : ((E i j ij : GL (Fin n) F) * E j i ij.symm).val =
        1 + single i j 1 + single j i 1 + single i i 1 := by
      change (1 + single i j 1) * (1 + single j i 1) = _
      rw [mul_add, add_mul, add_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, single_mul_single_same, mul_one]
      abel
    have lu : ((E j i ij.symm : GL (Fin n) F) * E i j ij).val =
        1 + single i j 1 + single j i 1 + single j j 1 := by
      change (1 + single j i 1) * (1 + single i j 1) = _
      rw [mul_add, add_mul, add_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, single_mul_single_same, mul_one]
      abel
    -- they differ by `e₁₁ - e₂₂`, whose first entry is 1
    have diff : single i i 1 = (single j j 1 : Matrix (Fin n) (Fin n) F) := by
      have := congrArg Units.val eq
      rw [ul, lu] at this
      exact add_left_cancel this
    have := congrFun (congrFun diff i) i
    rw [single_apply_same, single_apply_of_ne _ _ _ _ _ (fun c => ij c.1.symm)] at this
    exact one_ne_zero this

end Arche.Lessons.CertFour.LinBasics.NonAbelian

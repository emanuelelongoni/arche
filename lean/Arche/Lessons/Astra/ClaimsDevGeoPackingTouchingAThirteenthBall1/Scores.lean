import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Scores

open Finset
open scoped RealInnerProductSpace
noncomputable section

abbrev V := EuclideanSpace ℝ (Fin 3)
variable {N : ℕ} (x : Fin N → V)

def M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun a b => ∑ i, x i a * x i b

lemma coords (u v : V) : ⟪u, v⟫ = ∑ a, u a * v a := by
  simp [PiLp.inner_apply, mul_comm]

lemma trace (unit : ∀ i, ‖x i‖ = 1) : (M x).trace = N := by
  simp only [Matrix.trace, Matrix.diag_apply, M, Matrix.of_apply]
  rw [sum_comm]
  simp [← coords, unit]

lemma squares :
    ∑ a, ∑ b, M x a b ^ 2 = ∑ i, ∑ j, ⟪x i, x j⟫ ^ 2 := by
  simp only [M, Matrix.of_apply, coords, sq, sum_mul_sum]
  conv_lhs =>
    rw [← Fintype.sum_prod_type']
    arg 2
    ext a
    rw [← Fintype.sum_prod_type']
  conv_rhs =>
    rw [← Fintype.sum_prod_type']
    arg 2
    ext i
    rw [← Fintype.sum_prod_type']
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro a _
  ring

lemma diagonal (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.trace ^ 2 / 3 ≤ ∑ a, ∑ b, A a b ^ 2 := by
  calc
    _ ≤ ∑ a, A a a ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
      nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 1 1 - A 2 2),
        sq_nonneg (A 2 2 - A 0 0)]
    _ ≤ _ := sum_le_sum fun a _ => single_le_sum (f := fun b => A a b ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ a)

/-- Claim m4, including all ordered pairs and the diagonal. -/
theorem certificate (unit : ∀ i, ‖x i‖ = 1) :
    (∑ i, ∑ j, ⟪x i, x j⟫) = ‖∑ i, x i‖ ^ 2 ∧
    (M x).trace = N ∧
    (∑ a, ∑ b, M x a b ^ 2) = ∑ i, ∑ j, ⟪x i, x j⟫ ^ 2 ∧
    0 ≤ ∑ i, ∑ j, (⟪x i, x j⟫ ^ 2 - 1 / 3) := by
  refine ⟨?_, trace x unit, squares x, ?_⟩
  · simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
    exact sum_comm
  have h := diagonal (M x)
  rw [trace x unit, squares x] at h
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

end
end Arche.Lessons.Astra.ClaimsDevGeoPackingTouchingAThirteenthBall1.Scores

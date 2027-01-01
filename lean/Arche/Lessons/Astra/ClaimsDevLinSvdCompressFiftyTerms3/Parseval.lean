import Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms1.Residual

namespace Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms3.Parseval

open Arche.Lessons.SingularValues.Existence
open Arche.Lessons.SingularValues.Consequences
open Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms1
open scoped InnerProductSpace

variable {m n : ℕ}

lemma squares (B : Matrix (Fin m) (Fin n) ℝ)
    (v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (∑ i : Fin n, ‖B.toEuclideanLin (v i)‖ ^ 2) =
      ∑ r : Fin m, ∑ j : Fin n, (B r j)^2 := by
  let d := Residual.decomp B
  rw [Finset.sum_comm (f := fun r j => (B r j)^2), ← Residual.squares]
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, d.σ j ^ 2 * ‖⟪d.v j, v i⟫_ℝ‖ ^ 2 := by
      exact Finset.sum_congr rfl fun i _ => lengthSq d.v d.σ (gram d) (v i)
    _ = ∑ j : Fin n, d.σ j ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, v.sum_sq_norm_inner_left, d.v.orthonormal.1]
      simp
    _ = _ := by simp [Residual.sv, d]

end Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms3.Parseval

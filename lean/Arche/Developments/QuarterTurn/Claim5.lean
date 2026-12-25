import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Arche.Developments.QuarterTurn.Claim5

open Matrix

/-!
Certificate for the claim `m5` of `dev.lin.invariant.field.quarter-turn`, stated in the problem "The
ball in the middle". The proof is the one of the page.
-/

/-- Parts (a) and (b) of the problem: `det(A - I) = det(I - Aᵀ) = -det(A - I)`, so it is `0`. -/
theorem det_sub_one {n : ℕ} (hn : Odd n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ * A = 1)
    (hd : A.det = 1) : (A - 1).det = 0 := by
  have hA' : A * Aᵀ = 1 := mul_eq_one_comm.1 hA
  have h1 : (A - 1).det = (1 - Aᵀ).det := by
    rw [show A - 1 = A * (1 - Aᵀ) by rw [mul_sub, hA', mul_one], det_mul, hd, one_mul]
  have h2 : (1 - Aᵀ).det = (1 - A).det := by
    rw [← det_transpose (1 - A), transpose_sub, transpose_one]
  have h3 : (1 - A).det = -(A - 1).det := by
    rw [← neg_sub, det_neg, Fintype.card_fin, hn.neg_one_pow, neg_one_mul]
  linarith

/-- If `n` is odd and `A` is a real `n` by `n` matrix with `Aᵀ A = I` and `det A = 1`, then
`A v = v` for some `v ≠ 0`. For `n = 2` the quarter turn has both properties and fixes only `0`. -/
theorem certificate :
    (∀ n : ℕ, Odd n → ∀ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ * A = 1 → A.det = 1 →
      ∃ v : Fin n → ℝ, v ≠ 0 ∧ A *ᵥ v = v) ∧
    ((∀ x y : ℝ, !![0, 1; -1, 0] *ᵥ ![x, y] = ![y, -x]) ∧
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![0, 1; -1, 0] = 1 ∧
      (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 ∧
      ∀ v : Fin 2 → ℝ, !![0, 1; -1, 0] *ᵥ v = v ↔ v = 0) := by
  refine ⟨fun n hn A hA hd => ?_, fun x y => ?_, ?_, ?_, fun v => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.2 (det_sub_one hn A hA hd)
    rw [sub_mulVec, one_mulVec] at h
    exact ⟨v, hv, sub_eq_zero.1 h⟩
  · ext i
    fin_cases i <;> simp
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [transpose_apply]
    fin_cases i <;> fin_cases j <;> simp
  · simp [det_fin_two]
  · have h0 : v 1 = v 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
    have h1 : -v 0 = v 1 := by simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
    ext i
    fin_cases i
    · change v 0 = 0
      linarith
    · change v 1 = 0
      linarith
  · rintro rfl
    exact mulVec_zero _

end Arche.Developments.QuarterTurn.Claim5

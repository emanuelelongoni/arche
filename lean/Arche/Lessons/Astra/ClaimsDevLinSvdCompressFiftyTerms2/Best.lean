import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms2.Best

variable {K : Type*} [RCLike K]

lemma two (d : Fin 2 → K) : ‖diagonal d‖ = max ‖d 0‖ ‖d 1‖ := by
  rw [l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_)
    (max_le (norm_le_pi_norm d 0) (norm_le_pi_norm d 1))
  intro i
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma small (d : Fin 2 → K) (h : d 0 = 0 ∨ d 1 = 0) : (diagonal d).rank ≤ 1 := by
  classical
  rw [rank_diagonal, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
  rcases h with h|h <;> simp [h] <;> split <;> simp

theorem not_only_one (K : Type*) [RCLike K] :
    let A : Matrix (Fin 2) (Fin 2) K := diagonal ![3,2]
    let B : Matrix (Fin 2) (Fin 2) K := diagonal ![3,0]
    let C : Matrix (Fin 2) (Fin 2) K := diagonal ![5/2,0]
    let D : Matrix (Fin 2) (Fin 2) K := diagonal ![0,2]
    let E : Matrix (Fin 2) (Fin 2) K := 0
    (∀ M : Matrix (Fin 2) (Fin 2) K, M.rank ≤ 1 → 2 ≤ ‖A - M‖) ∧
    B ≠ C ∧ (B.rank ≤ 1 ∧ ‖A - B‖ = 2) ∧ (C.rank ≤ 1 ∧ ‖A - C‖ = 2) ∧
    (D.rank ≤ 1 ∧ ‖A - D‖ = 3) ∧ (E.rank ≤ 1 ∧ ‖A - E‖ = 3) := by
  intro A B C D E
  refine ⟨?_,?_,⟨small _ (.inr rfl),?_⟩,⟨small _ (.inr rfl),?_⟩,
    ⟨small _ (.inl rfl),?_⟩,⟨by simp [E],?_⟩⟩
  · intro M hM
    let P : Matrix (Fin 2) (Fin 2) K := diagonal ![1/3,1/2]
    have hP : ‖P‖ = 1/2 := by rw [two]; norm_num [norm_div, max_def]
    have inv : P * A = 1 := by
      unfold P A
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      fin_cases i <;> norm_num
    by_contra! h
    have hu := IsUnit.one_sub_of_norm_lt_one (show ‖P * (A - M)‖ < 1 from
      (norm_mul_le _ _).trans_lt (by rw [hP]; linarith))
    rw [mul_sub, inv, sub_sub_cancel] at hu
    have hr := (rank_mul_le_right P M).trans hM
    rw [rank_of_isUnit _ hu, Fintype.card_fin] at hr
    omega
  · intro h
    have e := congrArg (fun M => M 0 0) h
    norm_num [B,C] at e
  · rw [diagonal_sub,two]
    norm_num
  · rw [diagonal_sub,two]
    norm_num [show (3:K)-5/2 = 1/2 by ring, norm_div]
  · rw [diagonal_sub,two]
    norm_num
  · rw [show E = 0 from rfl, sub_zero, two]; norm_num

end Arche.Lessons.Astra.ClaimsDevLinSvdCompressFiftyTerms2.Best

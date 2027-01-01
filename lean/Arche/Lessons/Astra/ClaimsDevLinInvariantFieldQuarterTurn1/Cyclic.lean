import Arche.Lessons.Astra.ClaimsDevLinInvariantFieldQuarterTurn1.Shared

namespace Arche.Lessons.Astra.ClaimsDevLinInvariantFieldQuarterTurn1.Cyclic

open Shared Matrix

/-- Columns are v and Mv.  The three candidate v detect both off-diagonal
entries and then the difference of the diagonal entries. -/
lemma cyclic (M : Mat) (h : ¬ Scalar M) : ∃ U : Matˣ, M * U.val = U.val * companion M := by
  let B (x y : ℚ) : Mat :=
    !![x, M 0 0 * x + M 0 1 * y; y, M 1 0 * x + M 1 1 * y]
  have exists_basis : ∃ x y, (B x y).det ≠ 0 := by
    by_cases hc : M 1 0 = 0
    · by_cases hb : M 0 1 = 0
      · have hd : M 1 1 ≠ M 0 0 := by
          intro he
          apply h
          refine ⟨M 0 0, ?_⟩
          ext i j
          fin_cases i <;> fin_cases j <;> simp [hb, hc, he]
        exact ⟨1, 1, by simpa [B, det_fin_two, hb, hc, sub_eq_zero] using hd⟩
      · exact ⟨0, 1, by simpa [B, det_fin_two] using hb⟩
    · exact ⟨1, 0, by simpa [B, det_fin_two] using hc⟩
  obtain ⟨x, y, hxy⟩ := exists_basis
  refine ⟨(B x y).nonsingInvUnit (isUnit_iff_ne_zero.mpr hxy), ?_⟩
  change M * B x y = B x y * companion M
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [B, companion, Matrix.mul_apply, trace, det_fin_two, Fin.sum_univ_two] <;> ring

end Arche.Lessons.Astra.ClaimsDevLinInvariantFieldQuarterTurn1.Cyclic

import Arche.Lessons.Rank.Minors

set_option autoImplicit false

namespace Arche.Developments.RootInTheAnswer.Claim3

open Matrix

/-!
Certificate for the claim `m3` of `dev.lin.rank.minors.root-in-the-answer`, the family of matrices
in the section "Rank as a shape".
-/

/-- The matrix with the rows `(1, t)` and `(t, 1)`. -/
def A (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, t; t, 1]

/-- Its determinant is `1 - t ^ 2`. -/
theorem det_A (t : ℝ) : (A t).det = 1 - t ^ 2 := by
  simp [A, det_fin_two]
  ring

/-- The claim `m3`: the rank is 1 for `t = 1` and `t = -1`, and 2 for all other `t`. -/
theorem certificate (t : ℝ) :
    ((t = 1 ∨ t = -1) → (A t).rank = 1) ∧ (¬ (t = 1 ∨ t = -1) → (A t).rank = 2) := by
  have hle : (A t).rank ≤ 2 := rank_le_width _
  have hdet : (A t).det = 0 ↔ (t = 1 ∨ t = -1) := by
    rw [det_A, sub_eq_zero, eq_comm, sq_eq_one_iff]
  constructor
  · intro ht
    have h1 : 1 ≤ (A t).rank := by
      refine (Arche.Lessons.Rank.Minors.minors (A t) 1).1
        ⟨⟨![0], by decide⟩, ⟨![0], by decide⟩, ?_⟩
      rw [det_fin_one]
      simp [A]
    have h2 : (A t).rank ≠ 2 := by
      intro h
      have hu := mulVec_surjective_iff_isUnit.1
        (mulVec_surjective_iff_rank_eq_card.2 (h.trans (Fintype.card_fin 2).symm))
      exact ((isUnit_iff_isUnit_det _).1 hu).ne_zero (hdet.2 ht)
    omega
  · intro ht
    have hu : IsUnit (A t) := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (mt hdet.1 ht))
    simpa using rank_of_isUnit _ hu

end Arche.Developments.RootInTheAnswer.Claim3

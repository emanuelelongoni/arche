import Arche.Lessons.Rank.Minors

set_option autoImplicit false

namespace Arche.Developments.RootInTheAnswer.Claim2

open Matrix

/-!
Certificate for the claim `m2` of `dev.lin.rank.minors.root-in-the-answer`, the example in the
section "Marks in the matrix". Rows and columns are counted from 0 here, so the rows 1, 3 of the
page are the rows 0, 2.
-/

/-- The matrix of the example. -/
def A : Matrix (Fin 3) (Fin 3) ℚ := !![1, 2, 3; 2, 4, 6; 1, 1, 1]

/-- The claim `m2`. -/
theorem certificate :
    A.rank = 2 ∧ A.det = 0 ∧
    -- rows 1, 2 and columns 1, 2
    (A.submatrix ![0, 1] ![0, 1]).det = 0 ∧
    -- rows 1, 3 and columns 1, 2
    (A.submatrix ![0, 2] ![0, 1]).det = -1 := by
  have hd : A.det = 0 := by
    simp [A, det_fin_three]
    norm_num
  have h1 : (A.submatrix ![0, 2] ![0, 1]).det = -1 := by
    rw [det_fin_two]
    simp [A]
    norm_num
  refine ⟨le_antisymm ?_ ?_, hd, ?_, h1⟩
  · by_contra hlt
    obtain ⟨i, j, h⟩ := (Arche.Lessons.Rank.Minors.minors A 3).2 (by omega)
    have hi := (Finite.injective_iff_bijective.1 i.injective)
    have hj := (Finite.injective_iff_bijective.1 j.injective)
    have e : A.submatrix i j =
        (A.submatrix (Equiv.ofBijective i hi) id).submatrix id (Equiv.ofBijective j hj) := rfl
    rw [e, det_permute', det_permute, hd] at h
    simp at h
  · refine (Arche.Lessons.Rank.Minors.minors A 2).1
      ⟨⟨![0, 2], by decide⟩, ⟨![0, 1], by decide⟩, ?_⟩
    change (A.submatrix ![0, 2] ![0, 1]).det ≠ 0
    rw [h1]
    norm_num
  · rw [det_fin_two]
    simp [A]
    norm_num

end Arche.Developments.RootInTheAnswer.Claim2

import Arche.Lessons.Forms.Definite

namespace Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus2.Angles
open Matrix Arche.Lessons.Forms.Diagonal Arche.Lessons.Forms.Definite

def A (c : ℝ) : Mat 3 := !![1,c,c;c,1,c;c,c,1]

lemma minors (c : ℝ) :
    (corner (corner (A c))).det = 1 ∧ (corner (A c)).det = 1-c^2 ∧
    (A c).det = (1-c)^2*(1+2*c) := by
  have e : corner (A c) = !![1,c;c,1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [e]
  refine ⟨?_,?_,?_⟩
  · rw [det_fin_one]; rfl
  · simp [det_fin_two]; ring
  · simp [A,det_fin_three]; ring

lemma range_iff (c : ℝ) : positive (A c) ↔ -1/2 < c ∧ c < 1 := by
  have hs : (A c).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  obtain ⟨h1,h2,h3⟩ := minors c
  rw [bySplitting _ hs]
  simp only [leading,h1,h2,h3,and_true,zero_lt_one]
  constructor
  · rintro ⟨h,k⟩
    have a := pos_of_mul_pos_right h (sq_nonneg _)
    constructor
    · linarith
    · nlinarith [sq_nonneg (c-1)]
  · rintro ⟨h,k⟩
    exact ⟨mul_pos (sq_pos_of_pos (sub_pos.mpr k)) (by linarith),
      by nlinarith [mul_pos (sub_pos.mpr k) (show 0 < 1+c by linarith)]⟩

theorem equal_angles :
    (∀ c, positive (A c) ↔ -1/2 < c ∧ c < 1) ∧
    ¬positive (A (-3/5)) ∧ positive (A (-2/5)) ∧ positive (A (1/2)) ∧
    ¬positive (A 1) ∧ ¬positive (A 2) ∧
    0 < (A 2).det ∧ (corner (A 2)).det < 0 ∧
    (A 1).det = 0 ∧ (corner (A 1)).det = 0 := by
  refine ⟨range_iff, ?_⟩
  norm_num [range_iff,(minors 2).2.2,(minors 2).2.1,(minors 1).2.2,(minors 1).2.1]

end Arche.Lessons.Astra.ClaimsDevLinFormsInertiaNoMorePlus2.Angles

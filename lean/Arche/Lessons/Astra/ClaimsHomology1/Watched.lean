import Mathlib

namespace Arche.Lessons.Astra.ClaimsHomology1.Watched
open scoped InnerProductSpace
open Set
noncomputable section

/-- Cosine law in inner-product form. Two unwatched ends of a short
edge have inner product strictly greater than −1/2 as seen from P. -/
private lemma pair {A B P : ℂ} (h : dist A B ≤ Real.sqrt 3)
    (a : 1 < dist P A) (b : 1 < dist P B) :
    -(1/2 : ℝ) < ⟪A-P,B-P⟫_ℝ := by
  rw [dist_comm,dist_eq_norm] at a b
  have sq := pow_le_pow_left₀ dist_nonneg h 2
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), dist_eq_norm,
    show A-B = (A-P)-(B-P) by abel, norm_sub_sq_real] at sq
  nlinarith

/-- The three vectors to the sensors cannot all have length greater than
one. Otherwise the cosine bounds put them strictly to one side of the
line through P with normal the sum of those vectors. -/
theorem triangle {A B C P : ℂ} (ab : dist A B ≤ Real.sqrt 3)
    (bc : dist B C ≤ Real.sqrt 3) (ca : dist C A ≤ Real.sqrt 3)
    (inside : P ∈ convexHull ℝ ({A,B,C} : Set ℂ)) :
    dist P A ≤ 1 ∨ dist P B ≤ 1 ∨ dist P C ≤ 1 := by
  by_contra! h
  obtain ⟨a,b,c⟩ := h
  have u := pair ab a b
  have v := pair bc b c
  have w := pair ca c a
  let N := (A-P)+(B-P)+(C-P)
  have sides : ({A,B,C} : Set ℂ) ⊆ {X | ⟪N,P⟫_ℝ < ⟪N,X⟫_ℝ} := by
    rw [dist_comm,dist_eq_norm] at a b c
    intro X hx
    change ⟪N,P⟫_ℝ < ⟪N,X⟫_ℝ
    rw [← sub_pos, ← inner_sub_right]
    simp only [N,inner_add_left]
    simp only [mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with hx | hx | hx <;> subst X
    · rw [real_inner_self_eq_norm_sq,real_inner_comm (A-P) (B-P)]
      nlinarith
    · rw [real_inner_self_eq_norm_sq,real_inner_comm (B-P) (C-P)]
      nlinarith
    · rw [real_inner_self_eq_norm_sq,real_inner_comm (C-P) (A-P)]
      nlinarith
  have cv : Convex ℝ {X | ⟪N,P⟫_ℝ < ⟪N,X⟫_ℝ} :=
    convex_halfSpace_gt ⟨inner_add_right N,fun r y => real_inner_smul_right N y r⟩ _
  exact lt_irrefl ⟪N,P⟫_ℝ (convexHull_min sides cv inside)

end
end Arche.Lessons.Astra.ClaimsHomology1.Watched

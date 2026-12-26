import Arche.Lessons.Convex.Duality

namespace Arche.Lessons.Astra.LevelsAboveTreatises.BestLP
open Matrix Arche.Lessons.Convex.Duality
variable {I J : Type} [Fintype I] [Fintype J]

/-- Variables are unrestricted. Inequalities facing the other way
can be multiplied by -1. Split a free variable into two nonnegative
ones, so the two dual inequalities give an equality. -/
theorem certificate (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ)
    (feasible : ∃ x, A *ᵥ x ≤ b) (bounded : BddAbove ((c ⬝ᵥ ·) '' {x | A *ᵥ x ≤ b})) :
    ∃ M, IsGreatest ((c ⬝ᵥ ·) '' {x | A *ᵥ x ≤ b}) M ∧
      IsLeast ((b ⬝ᵥ ·) '' {y | 0 ≤ y ∧ Aᵀ *ᵥ y = c}) M := by
  let B : Matrix I (J ⊕ J) ℝ := Matrix.of fun i => Sum.elim (A i) (-(A i))
  let d := Sum.elim c (-c)
  let diff := fun z : J ⊕ J → ℝ => fun j => z (.inl j) - z (.inr j)
  have pair (r : J → ℝ) (z : J ⊕ J → ℝ) :
      Sum.elim r (-r) ⬝ᵥ z = r ⬝ᵥ diff z := by
    simp [dotProduct,Fintype.sum_sum_type,diff,mul_sub,Finset.sum_sub_distrib,sub_eq_add_neg]
  have eq (z : J ⊕ J → ℝ) : B *ᵥ z = A *ᵥ diff z := by
    ext i
    exact pair (A i) z
  have values : (d ⬝ᵥ ·) '' X B b = (c ⬝ᵥ ·) '' {x | A *ᵥ x ≤ b} := by
    ext v
    constructor
    · rintro ⟨z,⟨_,hz⟩,rfl⟩
      exact ⟨diff z,by change A *ᵥ diff z ≤ b; rwa [←eq],(pair c z).symm⟩
    · rintro ⟨x,hx,rfl⟩
      let z := Sum.elim (fun i => max (x i) 0) (fun i => max (-x i) 0)
      have dz : diff z = x := by
        ext i
        simp only [diff,z,Sum.elim_inl,Sum.elim_inr]
        rcases le_total (x i) 0 with h|h
        · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
        · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
      refine ⟨z,⟨?_,by rw [eq,dz]; exact hx⟩,?_⟩
      · rintro (i|i) <;> exact le_max_right _ _
      · exact (pair c z).trans (by rw [dz])
  have dual : Y B d = {y | 0 ≤ y ∧ Aᵀ *ᵥ y = c} := by
    ext y
    have l (j : J) : (Bᵀ *ᵥ y) (.inl j) = (Aᵀ *ᵥ y) j := rfl
    have r (j : J) : (Bᵀ *ᵥ y) (.inr j) = -(Aᵀ *ᵥ y) j := by
      simp [B,mulVec,dotProduct]
    constructor
    · rintro ⟨hy,h⟩
      refine ⟨hy,funext fun j => le_antisymm ?_ (h (.inl j))⟩
      have hh := h (.inr j)
      rw [r] at hh
      exact neg_le_neg_iff.mp hh
    · rintro ⟨hy,h⟩
      refine ⟨hy,?_⟩
      rintro (j|j)
      · rw [l,h]; exact le_rfl
      · rw [r,h]; exact le_rfl
  have inhabited : (X B b).Nonempty := by
    obtain ⟨x,hx⟩ := feasible
    have h : c ⬝ᵥ x ∈ (d ⬝ᵥ ·) '' X B b := by rw [values]; exact ⟨x,hx,rfl⟩
    obtain ⟨z,hz,_⟩ := h
    exact ⟨z,hz⟩
  rw [← values] at bounded ⊢
  rw [←dual]
  exact (duality B b d).2 inhabited bounded
end Arche.Lessons.Astra.LevelsAboveTreatises.BestLP

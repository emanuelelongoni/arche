import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber2.Perp

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The singular-vector equations give the image norm in the input coordinates.
Indices 0, 1, 2 correspond to the three axes in decreasing order. -/
lemma image_sq (A : E →ₗ[ℝ] E) (v u : OrthonormalBasis (Fin 3) ℝ E)
    (h₁ : A (v 0) = (5 : ℝ) • u 0) (h₂ : A (v 1) = (3 : ℝ) • u 1)
    (h₃ : A (v 2) = 0) (w : E) :
    ‖A w‖ ^ 2 = 25 * ⟪v 0, w⟫ ^ 2 + 9 * ⟪v 1, w⟫ ^ 2 := by
  have h := congrArg A (v.sum_repr' w)
  rw [Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul, h₁, h₂, h₃] at h
  rw [← h, ← real_inner_self_eq_norm_sq]
  simp only [smul_zero, add_zero, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, u.inner_eq_ite]
  norm_num
  ring

/-- The second axis attains both extrema. -/
theorem perpendicular_to_the_first (A : E →ₗ[ℝ] E) (v u : OrthonormalBasis (Fin 3) ℝ E)
    (h₁ : A (v 0) = (5 : ℝ) • u 0) (h₂ : A (v 1) = (3 : ℝ) • u 1)
    (h₃ : A (v 2) = 0) :
    IsGreatest {r : ℝ | ∃ w : E, ‖w‖ = 1 ∧ ⟪v 0, w⟫ = 0 ∧ ‖A w‖ = r} 3 ∧
    IsLeast {r : ℝ | ∃ w : E, ‖w‖ = 1 ∧ w ∈ Submodule.span ℝ ({v 0, v 1} : Set E) ∧
      ‖A w‖ = r} 3 := by
  have hw : ‖v 1‖ = 1 := v.orthonormal.1 _
  have ha : ‖A (v 1)‖ = 3 := by
    rw [h₂, norm_smul, u.orthonormal.1]
    norm_num
  refine ⟨⟨⟨v 1, hw, v.inner_eq_zero (by decide), ha⟩, ?_⟩,
    ⟨⟨v 1, hw, Submodule.subset_span (by simp), ha⟩, ?_⟩⟩
  · rintro _ ⟨w,hunit,hortho,rfl⟩
    have h := v.sum_sq_inner_right w
    rw [Fin.sum_univ_three, hunit, hortho] at h
    have hi := image_sq A v u h₁ h₂ h₃ w
    rw [hortho] at hi
    nlinarith [sq_nonneg ⟪v 2,w⟫]
  · rintro _ ⟨w,hunit,hspan,rfl⟩
    have hz : ⟪v 2,w⟫ = 0 := by
      obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hspan
      norm_num [inner_add_right, real_inner_smul_right, v.inner_eq_ite]
    have h := v.sum_sq_inner_right w
    rw [Fin.sum_univ_three, hunit, hz] at h
    nlinarith [image_sq A v u h₁ h₂ h₃ w, sq_nonneg ⟪v 0,w⟫, norm_nonneg (A w)]

end Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber2.Perp

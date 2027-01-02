import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber3.Expand

open scoped RealInnerProductSpace

theorem expand {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (dim : Module.finrank ℝ E = 2) (v w : E) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : ⟪v,w⟫ = 0) (u : E) (hu : ‖u‖ = 1) :
    ∃ a b : ℝ, a^2 + b^2 = 1 ∧ u = a • v + b • w := by
  have h' : ⟪w,v⟫ = 0 := (real_inner_comm _ _).trans h
  have hon : Orthonormal ℝ ![v,w] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hv, hw, h, h']
  have span := hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [dim])
  let b := OrthonormalBasis.mk hon span.ge
  refine ⟨⟪v,u⟫, ⟪w,u⟫, ?_, ?_⟩
  · simpa [b, OrthonormalBasis.coe_mk, Fin.sum_univ_two, hu] using b.sum_sq_inner_right u
  · simpa [b, OrthonormalBasis.coe_mk, Fin.sum_univ_two] using (b.sum_repr' u).symm

end Arche.Lessons.Astra.ClaimsDevLinSvdAxesCrossOnRubber3.Expand

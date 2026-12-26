import Arche.Lessons.Illuminations.ArmAnyChain

open InnerProductGeometry Real
open scoped RealInnerProductSpace

namespace Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Shared
open GeoCauchy.Shared GeoCauchy.Polygon GeoCauchy.ArmRemove

/-- Step 1. Convexity makes the three original vertices a basis. Matching the
Gram matrix on this basis makes the linear extension an isometry. -/
theorem triangle {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : ℕ → E) (p' : ℕ → F) (C : Convex 3 p)
    (h : ∀ i < 3, ∀ j < 3, ⟪p i, p j⟫ = ⟪p' i, p' j⟫) :
    ∃ T : E →ₗᵢ[ℝ] F, ∀ i < 3, T (p i) = p' i := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => p i j
  have hd : M.det ≠ 0 := by
    have eq : M.det = det (p 0) (p 1) (p 2) := by
      simp [M, Matrix.det_fin_three, det_eq]
      ring
    rw [eq]
    exact (C.pos 0 1 2 (by decide) (by decide) (by decide)).ne'
  have li : LinearIndependent ℝ (fun i : Fin 3 => p i) := by
    apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
    exact Matrix.linearIndependent_rows_of_det_ne_zero hd
  let b := basisOfLinearIndependentOfCardEqFinrank li (by simp [E])
  have hb (i : Fin 3) : b i = p i := by
    rw [show ⇑b = _ from coe_basisOfLinearIndependentOfCardEqFinrank _ _]
  let L := b.constr ℝ (fun i : Fin 3 => p' i)
  have hl (i : Fin 3) : L (b i) = p' i := b.constr_basis _ _ i
  have gram (i j : Fin 3) : ⟪L (b i), L (b j)⟫ = ⟪b i, b j⟫ := by
    rw [hl, hl, hb, hb]
    exact (h i i.isLt j j.isLt).symm
  have preserves (x y : E) : ⟪L x, L y⟫ = ⟪x, y⟫ := by
    rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, gram]
  refine ⟨L.isometryOfInner preserves, fun i hi => ?_⟩
  exact (congrArg L (hb ⟨i,hi⟩).symm).trans (hl ⟨i,hi⟩)

/-- Four vertices with independent differences affinely span all of three-space. -/
lemma span_four (s : Set E) (x a b c : E) (hx : x ∈ s) (ha : a ∈ s) (hb : b ∈ s)
    (hc : c ∈ s) (hd : det (a-x) (b-x) (c-x) ≠ 0) : affineSpan ℝ s = ⊤ := by
  let v : Fin 3 → E := ![a-x,b-x,c-x]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => v i j
  have hn : M.det ≠ 0 := by
    have eq : M.det = det (a-x) (b-x) (c-x) := by
      simp [M, v, Matrix.det_fin_three, det_eq]
      ring
    exact eq.symm ▸ hd
  have li : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
    exact Matrix.linearIndependent_rows_of_det_ne_zero hn
  have full : vectorSpan ℝ s = ⊤ := by
    apply top_unique
    rw [← li.span_eq_top_of_card_eq_finrank (by simp [E])]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact vsub_mem_vectorSpan ℝ ha hx
    · exact vsub_mem_vectorSpan ℝ hb hx
    · exact vsub_mem_vectorSpan ℝ hc hx
  apply top_unique
  intro y _
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (mem_affineSpan ℝ hx),
    direction_affineSpan, full]
  exact Submodule.mem_top

end Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Shared

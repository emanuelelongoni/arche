import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevGrpSylowOrderPqHowManyGroups1.Words
universe u

theorem certificate {X : Type u} (R : Set (FreeGroup X × FreeGroup X)) (a b : FreeGroup X)
    (h : a * b⁻¹ ∉ Subgroup.normalClosure ((fun r => r.1 * r.2⁻¹) '' R)) :
    ∃ (G : Type u) (_ : Group G) (f : X → G),
      (∀ r ∈ R, FreeGroup.lift f r.1 = FreeGroup.lift f r.2) ∧
      FreeGroup.lift f a ≠ FreeGroup.lift f b := by
  let N := Subgroup.normalClosure ((fun r : FreeGroup X × FreeGroup X => r.1 * r.2⁻¹) '' R)
  let π := QuotientGroup.mk' N
  let f := π ∘ FreeGroup.of
  have e : FreeGroup.lift f = π := by
    ext x
    exact FreeGroup.lift_apply_of
  have criterion (v w : FreeGroup X) : π v = π w ↔ v*w⁻¹ ∈ N := by
    rw [← mul_inv_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker]
    simp [π]
  refine ⟨FreeGroup X ⧸ N,inferInstance,f,?_⟩
  rw [e]
  refine ⟨fun r hr => (criterion _ _).mpr ?_,fun eq => h ((criterion _ _).mp eq)⟩
  exact Subgroup.subset_normalClosure ⟨r,hr,rfl⟩
end Arche.Lessons.Astra.ClaimsDevGrpSylowOrderPqHowManyGroups1.Words

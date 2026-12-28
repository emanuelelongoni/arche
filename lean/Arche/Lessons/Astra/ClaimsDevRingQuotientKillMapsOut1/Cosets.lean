import Mathlib.RingTheory.TwoSidedIdeal.Lattice

namespace Arche.Lessons.Astra.ClaimsDevRingQuotientKillMapsOut1.Cosets

/-- The sum J + I is the join in the lattice of two-sided ideals. -/
theorem certificate {R : Type*} [Ring R] (I J : TwoSidedIdeal R) :
    {x : R | ∃ j ∈ J, I.ringCon.mk' x = I.ringCon.mk' j} = ↑(J ⊔ I) := by
  ext x
  change (∃ j ∈ J, I.ringCon.mk' x = I.ringCon.mk' j) ↔ x ∈ J ⊔ I
  rw [TwoSidedIdeal.mem_sup]
  constructor
  · rintro ⟨j,hj,h⟩
    exact ⟨j,hj,x-j,(I.rel_iff x j).mp (I.ringCon.eq.mp h),add_sub_cancel _ _⟩
  · rintro ⟨j,hj,i,hi,rfl⟩
    exact ⟨j,hj,I.ringCon.eq.mpr ((I.rel_iff _ _).mpr (by simpa using hi))⟩

end Arche.Lessons.Astra.ClaimsDevRingQuotientKillMapsOut1.Cosets

import Mathlib

namespace Arche.Lessons.Cosets.Statements.IndexOfIntersectionDivides

open scoped Pointwise

variable {G : Type*} [Group G]

/-- Source: grp.cosets.index-of-intersection-divides. If the pointwise product
is the carrier of a subgroup, its index is finite and supplies the quotient
in the divisibility formula. -/
theorem indexOfIntersectionDivides (H K L : Subgroup G)
    (hH : H.index ≠ 0) (hK : K.index ≠ 0)
    (product : (L : Set G) = (H : Set G) * (K : Set G)) :
    L.index ≠ 0 ∧ H.index * K.index = (H ⊓ K).index * L.index ∧
      (H ⊓ K).index ∣ H.index * K.index := by
  have HL : H ≤ L := fun x hx => by
    change x ∈ (L : Set G)
    rw [product]
    exact Set.mem_mul.mpr ⟨x, hx, 1, K.one_mem, mul_one _⟩
  have KL : K ≤ L := fun x hx => by
    change x ∈ (L : Set G)
    rw [product]
    exact Set.mem_mul.mpr ⟨1, H.one_mem, x, hx, one_mul _⟩
  let f : (H ⧸ K.subgroupOf H) → (L ⧸ K.subgroupOf L) :=
    Quotient.map' (Subgroup.inclusion HL) (by
      intro x y eq
      have mem : x⁻¹ * y ∈ K.subgroupOf H := QuotientGroup.leftRel_apply.mp eq
      exact QuotientGroup.leftRel_apply.mpr mem)
  have inj : Function.Injective f := by
    refine fun x y => Quotient.inductionOn₂ x y ?_
    intro x y eq
    have same : (Subgroup.inclusion HL x : L ⧸ K.subgroupOf L) =
        (Subgroup.inclusion HL y : L ⧸ K.subgroupOf L) := eq
    have mem := QuotientGroup.eq.mp same
    exact QuotientGroup.eq.mpr mem
  have onto : Function.Surjective f := by
    intro q
    refine Quotient.inductionOn' q ?_
    intro x
    have mem : x.val ∈ (H : Set G) * (K : Set G) :=
      product ▸ (show x.val ∈ (L : Set G) from x.property)
    obtain ⟨h, hh, k, hk, eq⟩ := Set.mem_mul.mp mem
    refine ⟨(⟨h, hh⟩ : H), QuotientGroup.eq.mpr ?_⟩
    change h⁻¹ * x.val ∈ K
    rw [← eq, inv_mul_cancel_left]
    exact hk
  have relative : K.relIndex H = K.relIndex L := Nat.card_congr (Equiv.ofBijective f ⟨inj, onto⟩)
  have equation : (H ⊓ K).index * L.index = H.index * K.index := by
    rw [← Subgroup.relIndex_mul_index (inf_le_left : H ⊓ K ≤ H), Subgroup.inf_relIndex_left,
      relative, mul_comm (K.relIndex L) H.index, mul_assoc, Subgroup.relIndex_mul_index KL]
  have finite : L.index ≠ 0 := by
    intro zero
    exact mul_ne_zero hH hK (by simpa only [zero, mul_zero] using equation.symm)
  exact ⟨finite, equation.symm, ⟨L.index, equation.symm⟩⟩

end Arche.Lessons.Cosets.Statements.IndexOfIntersectionDivides

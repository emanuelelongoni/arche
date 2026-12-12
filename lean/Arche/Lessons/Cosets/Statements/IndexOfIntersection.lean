import Mathlib

namespace Arche.Lessons.Cosets.Statements.IndexOfIntersection

open scoped Pointwise

variable {G : Type*} [Group G]

/-- Source: grp.cosets.index-of-intersection. Inclusion of representatives induces
the stated embedding, with image the left cosets contained in the product set. -/
theorem indexOfIntersection (H K : Subgroup G) :
    ∃ f : (H ⧸ (H ⊓ K).subgroupOf H) ↪ G ⧸ K,
      (∀ h : H, f (QuotientGroup.mk h) = QuotientGroup.mk (h : G)) ∧
      (∀ g : G, (g : G ⧸ K) ∈ Set.range f ↔ g • (K : Set G) ⊆ (H : Set G) * (K : Set G)) ∧
      Cardinal.mk (H ⧸ (H ⊓ K).subgroupOf H) ≤ Cardinal.mk (G ⧸ K) ∧
      (K.index ≠ 0 → (H ⊓ K).relIndex H ≠ 0 ∧
        ((H ⊓ K).relIndex H = K.index ↔ (H : Set G) * (K : Set G) = Set.univ)) := by
  let f : (H ⧸ (H ⊓ K).subgroupOf H) ↪ G ⧸ K :=
    { toFun := Quotient.map' (fun h : H => h.val) (by
        intro x y h
        exact QuotientGroup.leftRel_apply.mpr ((QuotientGroup.leftRel_apply.mp h).2))
      inj' := by
        intro x y
        refine Quotient.inductionOn₂ x y ?_
        intro h k eq
        exact QuotientGroup.eq.mpr
          ⟨H.mul_mem (H.inv_mem h.property) k.property, QuotientGroup.eq.mp eq⟩ }
  have own (g : G) : g ∈ g • (K : Set G) := (mem_leftCoset_iff g).mpr (by simp)
  have image (g : G) : (g : G ⧸ K) ∈ Set.range f ↔
      g • (K : Set G) ⊆ (H : Set G) * (K : Set G) := by
    constructor
    · rintro ⟨q, hq⟩
      revert hq
      refine Quotient.inductionOn' q ?_
      intro h eq
      have same : (h.val : G ⧸ K) = (g : G ⧸ K) := eq
      rw [← (leftCoset_eq_iff K).mpr (QuotientGroup.eq.mp same)]
      intro x mem
      exact Set.mem_mul.mpr ⟨h.val, h.property, h.val⁻¹ * x, (mem_leftCoset_iff _).mp mem,
        mul_inv_cancel_left _ _⟩
    · intro included
      obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp
        (included (own g))
      refine ⟨QuotientGroup.mk (⟨h, hh⟩ : H), QuotientGroup.eq.mpr ?_⟩
      change h⁻¹ * (h * k) ∈ K
      change k ∈ K at hk
      simpa only [inv_mul_cancel_left] using hk
  refine ⟨f, fun _ => rfl, image, Cardinal.mk_le_of_injective f.injective, ?_⟩
  intro finite
  let : Finite (G ⧸ K) := Subgroup.index_ne_zero_iff_finite.mp finite
  let : Finite (H ⧸ (H ⊓ K).subgroupOf H) := Finite.of_injective f f.injective
  let : Fintype (G ⧸ K) := Fintype.ofFinite _
  let : Fintype (H ⧸ (H ⊓ K).subgroupOf H) := Fintype.ofFinite _
  refine ⟨Nat.card_pos.ne', ?_⟩
  change Nat.card (H ⧸ (H ⊓ K).subgroupOf H) = Nat.card (G ⧸ K) ↔ _
  simp only [Nat.card_eq_fintype_card]
  have onto : Function.Surjective f ↔ (H : Set G) * (K : Set G) = Set.univ := by
    constructor
    · intro surj
      exact Set.eq_univ_of_forall fun g => (image g).mp (surj (QuotientGroup.mk g))
        (own g)
    · intro eq q
      refine Quotient.inductionOn' q fun g => (image g).mpr ?_
      rw [eq]
      exact Set.subset_univ _
  rw [← onto]
  exact ⟨fun eq => ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, eq⟩).2,
    fun surj => Fintype.card_congr (Equiv.ofBijective f ⟨f.injective, surj⟩)⟩

end Arche.Lessons.Cosets.Statements.IndexOfIntersection

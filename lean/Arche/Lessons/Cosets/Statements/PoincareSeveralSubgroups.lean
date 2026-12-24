import Mathlib

namespace Arche.Lessons.Cosets.Statements.PoincareSeveralSubgroups

open scoped Pointwise

variable {G : Type*} [Group G]

/-- Source: grp.cosets.poincare-several-subgroups. The canonical tuple map is
injective, and the index bound is sharp precisely when it is onto, equivalently
when every tuple of left cosets has a common representative. -/
theorem poincareSeveralSubgroups {n : ℕ} (H : Fin n → Subgroup G)
    (finite : ∀ i, (H i).index ≠ 0) :
    ∃ f : (G ⧸ ⨅ i, H i) → (∀ i, G ⧸ H i),
      (∀ g : G, f (QuotientGroup.mk g) = fun _ => QuotientGroup.mk g) ∧
      Function.Injective f ∧ (⨅ i, H i).index ≠ 0 ∧
      (⨅ i, H i).index ≤ ∏ i, (H i).index ∧
      ((⨅ i, H i).index = ∏ i, (H i).index ↔ Function.Surjective f) ∧
      (Function.Surjective f ↔ ∀ a : Fin n → G, ∃ g : G, ∀ i, g ∈ a i • (H i : Set G)) := by
  classical
  let f : (G ⧸ ⨅ i, H i) → (∀ i, G ⧸ H i) :=
    Quotient.lift (fun g i => QuotientGroup.mk g) (by
      intro x y h
      funext i
      exact QuotientGroup.eq.mpr (Subgroup.mem_iInf.mp (QuotientGroup.leftRel_apply.mp h) i))
  have inj : Function.Injective f := by
    refine fun x y => Quotient.inductionOn₂ x y ?_
    intro x y eq
    exact QuotientGroup.eq.mpr (Subgroup.mem_iInf.mpr fun i => QuotientGroup.eq.mp (congrFun eq i))
  let : ∀ i, Finite (G ⧸ H i) := fun i => Subgroup.index_ne_zero_iff_finite.mp (finite i)
  let : Finite (G ⧸ ⨅ i, H i) := Finite.of_injective f inj
  let : Fintype (G ⧸ ⨅ i, H i) := Fintype.ofFinite _
  let : Fintype (∀ i, G ⧸ H i) := Fintype.ofFinite _
  refine ⟨f, fun _ => rfl, inj, Subgroup.index_iInf_ne_zero finite, Subgroup.index_iInf_le H, ?_, ?_⟩
  · have count : Nat.card (∀ i, G ⧸ H i) = ∏ i, (H i).index := by
      rw [Nat.card_pi]
      rfl
    rw [← count, Subgroup.index_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact ⟨fun eq => ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, eq⟩).2,
      fun onto => Fintype.card_congr (Equiv.ofBijective f ⟨inj, onto⟩)⟩
  · constructor
    · intro onto a
      obtain ⟨q, hq⟩ := onto (fun i => (a i : G ⧸ H i))
      revert hq
      refine Quotient.inductionOn' q ?_
      intro g eq
      exact ⟨g, fun i => (mem_leftCoset_iff (a i)).mpr (QuotientGroup.eq.mp (congrFun eq i).symm)⟩
    · intro meet tuple
      have repr (i : Fin n) : ∃ a : G, (a : G ⧸ H i) = tuple i :=
        Quotient.exists_rep (tuple i)
      choose a ha using repr
      obtain ⟨g, hg⟩ := meet a
      refine ⟨QuotientGroup.mk g, funext fun i => ?_⟩
      exact (QuotientGroup.eq.mpr ((mem_leftCoset_iff (a i)).mp (hg i))).symm.trans (ha i)

end Arche.Lessons.Cosets.Statements.PoincareSeveralSubgroups

import Mathlib

namespace Arche.Lessons.Astra.FreeFinitelyGeneratedGroups1.Extension
open Subgroup Group

theorem extension {G Q : Type*} [Group G] [Group Q] (N : Subgroup G) [N.Normal]
    (φ : G →* Q) :
    (∀ [Group.FG G], Group.FG φ.range ∧ rank φ.range ≤ rank G ∧ Group.FG (G ⧸ N) ∧ rank (G ⧸ N) ≤ rank G) ∧
    (∀ [Group.FG N] [Group.FG (G ⧸ N)], ∃ _ : Group.FG G, rank G ≤ rank N + rank (G ⧸ N)) ∧
    (Group.FG G → Countable G) := by
  classical
  refine ⟨fun [_] => ⟨inferInstance, rank_range_le, inferInstance,
    rank_le_of_surjective _ (QuotientGroup.mk'_surjective N)⟩, ?_, ?_⟩
  · intro h₁ h₂
    obtain ⟨Y, hy, hY⟩ := rank_spec N
    obtain ⟨X, hx, hX⟩ := rank_spec (G ⧸ N)
    let p := QuotientGroup.mk' N
    obtain ⟨s, hs⟩ := (QuotientGroup.mk'_surjective N).hasRightInverse
    let S := Y.image N.subtype ∪ X.image s
    let L := closure (S : Set G)
    have hN : N ≤ L := by
      have eq : N = closure (N.subtype '' (Y : Set N)) := by
        rw [← MonoidHom.map_closure, hY, Subgroup.map_top, N.range_subtype]
      rw [eq]
      apply Subgroup.closure_mono
      simp only [S, Finset.coe_union, Finset.coe_image]
      exact Set.subset_union_left
    have htop : L.map p = ⊤ := by
      apply top_unique
      rw [← hX]
      apply (Subgroup.closure_le _).mpr
      intro x h
      refine ⟨s x, subset_closure ?_, hs x⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    have hL : L = ⊤ := by
      apply top_unique
      intro g _
      obtain ⟨w, hw, he⟩ := show p g ∈ L.map p from htop.symm ▸ mem_top _
      have hn : w⁻¹ * g ∈ N := QuotientGroup.eq.mp he
      simpa using L.mul_mem hw (hN hn)
    have : Group.FG G := Group.fg_iff'.mpr ⟨_, S, rfl, hL⟩
    refine ⟨this, (rank_le (S := S) hL).trans ?_⟩
    rw [← hy, ← hx]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  · intro h
    obtain ⟨A, hA, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp h
    let := hA.fintype
    exact hf.countable

end Arche.Lessons.Astra.FreeFinitelyGeneratedGroups1.Extension

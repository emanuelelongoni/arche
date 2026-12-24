import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check04

theorem certificate {G H : Type*} [Group G] [Group H] (f : G →* H)
    (N : Subgroup G) [N.Normal] (h : N < f.ker) :
    (∃ g : G ⧸ N → H, ∀ a : G, g a = f a) ∧
    ∀ g : G ⧸ N → H, (∀ a : G, g a = f a) →
      g 1 = 1 ∧ (∀ x y, g (x * y) = g x * g y) ∧ ¬ Function.Injective g := by
  let L := QuotientGroup.lift N f h.le
  refine ⟨⟨L, fun _ => rfl⟩, fun g hg => ?_⟩
  have he : g = ⇑L := by
    funext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    exact hg a
  refine ⟨by rw [he, map_one], fun x y => by rw [he, map_mul], fun hi => h.not_ge ?_⟩
  intro a ha
  apply (QuotientGroup.eq_one_iff a).mp
  apply hi
  rw [hg, he, map_one]
  exact ha

#print axioms certificate
end Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check04

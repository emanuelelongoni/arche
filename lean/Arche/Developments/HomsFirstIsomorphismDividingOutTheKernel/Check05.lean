import Mathlib.GroupTheory.QuotientGroup.Basic

namespace Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check05

theorem certificate {G H : Type*} [Group G] [Group H] (f : G →* H) :
    (∀ a b : G, (a : G ⧸ f.ker) = b → f a = f b) ∧
    (∀ a b : G, f a = f b → (a : G ⧸ f.ker) = b) ∧
    (∃ g : G ⧸ f.ker → H, (∀ a : G, g a = f a) ∧ Function.Injective g) ∧
    ∀ N : Subgroup G, ∀ [N.Normal], N < f.ker →
      (∀ a b : G, (a : G ⧸ N) = b → f a = f b) ∧
      ∃ a b : G, f a = f b ∧ (a : G ⧸ N) ≠ b := by
  refine ⟨fun a b h => congrArg (QuotientGroup.kerLift f) h,
    fun a b h => QuotientGroup.kerLift_injective f h,
    ⟨QuotientGroup.kerLift f, fun _ => rfl, QuotientGroup.kerLift_injective f⟩, ?_⟩
  intro N _ h
  refine ⟨fun a b e => congrArg (QuotientGroup.lift N f h.le) e, ?_⟩
  obtain ⟨a, ha, hn⟩ := Set.exists_of_ssubset (show (N : Set G) ⊂ f.ker from h)
  exact ⟨a, 1, (show f a = 1 from ha).trans (map_one f).symm,
    fun e => hn ((QuotientGroup.eq_one_iff a).mp e)⟩

#print axioms certificate
end Arche.Developments.HomsFirstIsomorphismDividingOutTheKernel.Check05

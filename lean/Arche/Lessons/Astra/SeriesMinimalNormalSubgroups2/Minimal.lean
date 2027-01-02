import Arche.Lessons.Astra.SeriesMinimalNormalSubgroups2.Converse
import Mathlib
namespace Arche.Lessons.Astra.SeriesMinimalNormalSubgroups2.Minimal
theorem forward {G : Type*} [Group G] (N : Subgroup G) (hn : N.Normal) (ne : N ≠ ⊥)
    (minimal : ∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) :
    Nontrivial N ∧ ∀ C : Subgroup N, C.Characteristic → C = ⊥ ∨ C = ⊤ := by
  refine ⟨N.nontrivial_iff_ne_bot.mpr ne, fun C hc => ?_⟩
  -- Conjugation restricts to an automorphism of N, so it preserves C.
  have normal : (C.map N.subtype).Normal := inferInstance
  have inside : C.map N.subtype ≤ N := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have inj := Subgroup.map_injective N.subtype_injective
  rcases minimal _ normal inside with h | h
  · exact Or.inl (inj (h.trans (Subgroup.map_bot _).symm))
  · right
    apply inj
    rw [h, Subgroup.map_top, Subgroup.range_subtype]

theorem certificate :
    (∀ {G : Type*} [Group G] (N : Subgroup G), N.Normal → N ≠ ⊥ →
      (∀ M : Subgroup G, M.Normal → M ≤ N → M = ⊥ ∨ M = N) →
      Nontrivial N ∧ ∀ C : Subgroup N, C.Characteristic → C = ⊥ ∨ C = ⊤) ∧
    (∃ (G : Type) (_ : Group G) (N : Subgroup G), N.Normal ∧ Nontrivial N ∧
      (∀ C : Subgroup N, C.Characteristic → C = ⊥ ∨ C = ⊤) ∧
      ∃ H : Subgroup G, H.Normal ∧ H ≠ ⊥ ∧ H < N) :=
  ⟨fun N => forward N, Converse.example_exists⟩
end Arche.Lessons.Astra.SeriesMinimalNormalSubgroups2.Minimal

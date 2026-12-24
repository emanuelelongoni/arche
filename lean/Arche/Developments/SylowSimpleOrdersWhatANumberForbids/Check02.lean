import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared

namespace Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Check02

open Shared

/-- In every group of order `351` with more than one Sylow `13`-subgroup there are `27` of these,
they hold `324` elements of order `13`, and exactly `27` elements do not have order `13`. For the
prime `3`: these `27` elements are the only Sylow `3`-subgroup, and it is normal. -/
theorem certificate (G : Type*) [Group G] (hG : Nat.card G = 351)
    (several : 1 < Nat.card (Sylow 13 G)) :
    Nat.card (Sylow 13 G) = 27 ∧
    {g : G | orderOf g = 13}.ncard = 324 ∧
    {g : G | orderOf g ≠ 13}.ncard = 27 ∧
    Nat.card (Sylow 3 G) = 1 ∧
    ∀ P : Sylow 3 G, (P : Set G) = {g : G | orderOf g ≠ 13} ∧ (P : Subgroup G).Normal := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have n13 : Nat.card (Sylow 13 G) = 27 := by
    have a := allowed (p := 13) (G := G)
    rw [hG] at a
    have key : ∀ k ∈ List.range 352, k ∣ 351 → k % 13 = 1 → 1 < k → k = 27 := by decide +kernel
    exact key _ (List.mem_range.mpr (by have := Nat.le_of_dvd (by decide) a.1; omega)) a.1 a.2
      several
  have c13 : ∀ P : Sylow 13 G, Nat.card P = 13 := fun P => by
    simpa using sylowCard (p := 13) (n := 1) (m := 27) (by rw [hG]; rfl) (by decide) P
  have c3 : ∀ P : Sylow 3 G, Nat.card P = 27 := fun P => by
    simpa using sylowCard (p := 3) (n := 3) (m := 13) (by rw [hG]; rfl) (by decide) P
  have e13 : {g : G | orderOf g = 13}.ncard = 324 := by rw [elementsOfOrder c13, n13]
  have rest : {g : G | orderOf g ≠ 13}.ncard = 27 := by
    have h := Set.ncard_add_ncard_compl {g : G | orderOf g = 13}
    rw [e13, hG] at h
    have : {g : G | orderOf g ≠ 13} = {g : G | orderOf g = 13}ᶜ := rfl
    rw [this]; omega
  have whole : ∀ P : Sylow 3 G, (P : Set G) = {g : G | orderOf g ≠ 13} := by
    intro P
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · intro g hg h13
      have d : orderOf (⟨g, hg⟩ : P) ∣ Nat.card P := orderOf_dvd_natCard _
      rw [c3 P, ← Subgroup.orderOf_coe] at d
      have h : orderOf g = 13 := h13
      exact absurd (h ▸ d) (by decide)
    · rw [rest, ← Nat.card_coe_set_eq]
      exact (c3 P).ge
  have one : Nat.card (Sylow 3 G) = 1 := by
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun P Q => ?_⟩, Sylow.nonempty⟩
    exact SetLike.coe_injective ((whole P).trans (whole Q).symm)
  exact ⟨n13, e13, rest, one, fun P => ⟨whole P, normalOfOne one P⟩⟩

end Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Check02

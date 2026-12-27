import Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
namespace Arche.Lessons.Astra.ClassificationOrderCompleteness1.Count
open Arche.Developments.SylowSimpleOrdersWhatANumberForbids.Shared
variable {G : Type*} [Group G]


lemma card3 (hG : Nat.card G = 12) (P : Sylow 3 G) : Nat.card P = 3 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  exact sylowCard (n := 1) (m := 4) (by rw [hG]; rfl) (by decide) P

lemma card2 (hG : Nat.card G = 12) (V : Sylow 2 G) : Nat.card V = 4 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  exact sylowCard (n := 2) (m := 3) (by rw [hG]; rfl) (by decide) V

theorem count (hG : Nat.card G = 12) :
    (Nat.card (Sylow 3 G) = 1 ∧ ∀ P : Sylow 3 G, P.toSubgroup.Normal) ∨
    (Nat.card (Sylow 3 G) = 4 ∧ Nat.card {x : G // orderOf x = 3} = 8 ∧
      Nat.card (Sylow 2 G) = 1 ∧ ∀ V : Sylow 2 G, V.toSubgroup.Normal ∧
        Nat.card V = 4 ∧ ∀ x : G, x ∈ V ↔ orderOf x ≠ 3) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := G)
  have hi := P.toSubgroup.card_mul_index
  rw [show Nat.card P.toSubgroup = 3 from card3 hG P,hG] at hi
  have hd := P.card_dvd_index
  rw [show P.toSubgroup.index = 4 by omega] at hd
  have hc := (allowed (p := 3) (G := G)).2
  by_cases h : Nat.card (Sylow 3 G) = 1
  · exact Or.inl ⟨h,normalOfOne h⟩
  have hf : Nat.card (Sylow 3 G) = 4 := by
    have := Nat.le_of_dvd (by decide) hd
    omega
  have he := elementsOfOrder (card3 hG)
  rw [hf] at he
  have other (V : Sylow 2 G) : (V : Set G) = {x : G | orderOf x = 3}ᶜ := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · intro x hx h3
      change orderOf x = 3 at h3
      have d := orderOf_dvd_natCard (⟨x,hx⟩ : V)
      rw [← Subgroup.orderOf_coe] at d
      change orderOf x ∣ Nat.card V.toSubgroup at d
      rw [card2 hG V,h3] at d
      exact (by decide : ¬ 3 ∣ 4) d
    · rw [Set.ncard_compl, hG, he, ← Nat.card_coe_set_eq]
      exact (card2 hG V).ge
  have h2 : Nat.card (Sylow 2 G) = 1 := Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun V W => Sylow.ext (SetLike.coe_injective ((other V).trans (other W).symm))⟩,inferInstance⟩
  rw [← Nat.card_coe_set_eq] at he
  exact Or.inr ⟨hf,he,h2,fun V => ⟨normalOfOne h2 V,card2 hG V,fun x =>
    Set.ext_iff.mp (other V) x⟩⟩

end Arche.Lessons.Astra.ClassificationOrderCompleteness1.Count

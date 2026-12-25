import Arche.Lessons.CertFour.AbDual.ExtensionCount
import Arche.Lessons.CertFour.AbDual.DoubleDualSeparate

namespace Arche.Lessons.CertFour.AbDual.AnnihilatorCount
open Shared

variable {G : Type*} [CommGroup G] [Finite G]

omit [Finite G] in
theorem perp_eq (H : Subgroup G) : perp H = (res H).ker := (res_ker H).symm

omit [Finite G] in
/-- `X_⊥` is the intersection of the kernels of the characters in `X`. -/
theorem coperp_eq (X : Subgroup (Dual G)) : coperp X = ⨅ χ : X, (χ : Dual G).ker := by
  ext g
  rw [Subgroup.mem_iInf, mem_coperp]
  exact ⟨fun h χ => h χ χ.2, fun h χ hχ => h ⟨χ, hχ⟩⟩

/-- `G^ / H^⊥` is the dual of `H`: restriction is onto with kernel `H^⊥`. -/
theorem quotient_perp (H : Subgroup G) :
    ∃ e : (Dual G ⧸ perp H) ≃* Dual H, ∀ χ : Dual G, e (χ : Dual G ⧸ perp H) = res H χ := by
  obtain ⟨-, h2, -⟩ := ExtensionOneElement.characterExtension G
  let e := (QuotientGroup.quotientMulEquivOfEq (perp_eq H)).trans
    (QuotientGroup.quotientKerEquivOfSurjective (res H) (h2 H).1)
  exact ⟨e, fun _ => rfl⟩

theorem card_perp (H : Subgroup G) : Nat.card (perp H) = H.index := by
  obtain ⟨e, -⟩ := ExtensionCount.quotient_dual H
  rw [← Nat.card_congr e.toEquiv, (ExtensionOneElement.characterExtension (G ⧸ H)).2.2.1,
    Subgroup.index_eq_card]

theorem card_dual : Nat.card (Dual G) = Nat.card G :=
  (ExtensionOneElement.characterExtension G).2.2.1

/-- The count for `X_⊥`: evaluation carries it onto the annihilator of `X` in the double dual. -/
theorem card_coperp (X : Subgroup (Dual G)) : Nat.card (coperp X) = X.index := by
  have : Finite (Dual G) := ExtensionCount.finite_dual G
  obtain ⟨e, he⟩ := DoubleDualSeparate.doubleDual G
  rw [← card_perp X]
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun g => by
    change (∀ χ ∈ X, χ g = 1) ↔ ∀ χ ∈ X, e g χ = 1
    simp only [he])

theorem coperp_perp (H : Subgroup G) : coperp (perp H) = H := by
  have : Finite (Dual G) := ExtensionCount.finite_dual G
  symm
  apply Subgroup.eq_of_le_of_card_ge (fun h hh χ hχ => hχ h hh)
  have h1 := (perp H).index_mul_card
  rw [card_perp, card_dual, ← H.index_mul_card, mul_comm] at h1
  rw [card_coperp]
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero H.index_ne_zero_of_finite) h1).le

theorem perp_coperp (X : Subgroup (Dual G)) : perp (coperp X) = X := by
  have : Finite (Dual G) := ExtensionCount.finite_dual G
  symm
  apply Subgroup.eq_of_le_of_card_ge (fun χ hχ g hg => hg χ hχ)
  have h1 := (coperp X).index_mul_card
  rw [card_coperp, ← card_dual, ← X.index_mul_card, mul_comm] at h1
  rw [card_perp]
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero X.index_ne_zero_of_finite) h1).le

/-- Source: `grp.abelian.annihilator-correspondence.proof-count`. -/
theorem annihilatorCorrespondence (G : Type*) [CommGroup G] [Finite G] :
    -- 1. both annihilators are subgroups
    ((∀ H : Subgroup G, ((perp H : Subgroup (Dual G)) : Set (Dual G)) =
        {χ | ∀ h ∈ H, χ h = 1}) ∧
      ∀ X : Subgroup (Dual G), ((coperp X : Subgroup G) : Set G) = {g | ∀ χ ∈ X, χ g = 1}) ∧
    -- 2. the two isomorphisms and the size
    (∀ H : Subgroup G, Nonempty (perp H ≃* Dual (G ⧸ H)) ∧
      Nonempty ((Dual G ⧸ perp H) ≃* Dual H) ∧ Nat.card (perp H) = H.index) ∧
    -- 3. the maps are inverse to each other
    ((∀ H : Subgroup G, coperp (perp H) = H) ∧ (∀ X : Subgroup (Dual G), perp (coperp X) = X) ∧
      Function.Bijective (perp : Subgroup G → Subgroup (Dual G))) ∧
    -- 4. inclusions are reversed
    (∀ H K : Subgroup G, H ≤ K ↔ perp K ≤ perp H) ∧
    -- the ends of the correspondence, and orders against indices
    perp (⊥ : Subgroup G) = ⊤ ∧ perp (⊤ : Subgroup G) = ⊥ ∧
    ∀ H : Subgroup G, (perp H).index = Nat.card H := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun H => ⟨?_, ?_, card_perp H⟩,
    ⟨coperp_perp, perp_coperp, ?_⟩, fun H K => ⟨?_, ?_⟩, ?_, ?_, fun H => ?_⟩
  · obtain ⟨e, -⟩ := ExtensionCount.quotient_dual H
    exact ⟨e.symm⟩
  · obtain ⟨e, -⟩ := quotient_perp H
    exact ⟨e⟩
  · exact Function.bijective_iff_has_inverse.2 ⟨coperp, coperp_perp, perp_coperp⟩
  · exact fun h χ hχ x hx => hχ x (h hx)
  · intro h
    have h1 : coperp (perp H) ≤ coperp (perp K) := fun g hg χ hχ => hg χ (h hχ)
    rwa [coperp_perp, coperp_perp] at h1
  · rw [eq_top_iff]
    intro χ _ g hg
    rw [Subgroup.mem_bot.1 hg, map_one]
  · rw [eq_bot_iff]
    intro χ hχ
    exact Subgroup.mem_bot.2 (MonoidHom.ext fun g => hχ g trivial)
  · obtain ⟨e, -⟩ := quotient_perp H
    rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, card_dual]

end Arche.Lessons.CertFour.AbDual.AnnihilatorCount

import Mathlib

namespace Arche.Lessons.Astra.ClaimsForgetting1.Partners
noncomputable section

open CommGroup
variable {G : Type*} [CommGroup G] [Finite G]

def partner (H : Subgroup G) : Subgroup (G →* ℂˣ) :=
  (MonoidHom.domRestrictHom H ℂˣ).ker

omit [Finite G] in
lemma mem (H : Subgroup G) (χ : G →* ℂˣ) :
    χ ∈ partner H ↔ ∀ g ∈ H, χ g = 1 := by
  change χ.domRestrict H = 1 ↔ _
  exact ⟨fun h g hg => DFunLike.congr_fun h ⟨g,hg⟩,fun h => MonoidHom.ext fun x => h x x.property⟩

lemma size (H : Subgroup G) : Nat.card (partner H) = Nat.card G / Nat.card H := by
  rw [partner,Nat.card_congr (MonoidHom.domRestrictHomKerEquiv ℂˣ H).toEquiv,
    card_monoidHom_of_hasEnoughRootsOfUnity,H.card_eq_card_quotient_mul_card_subgroup,
    Nat.mul_div_cancel _ Nat.card_pos]

lemma separates {H K : Subgroup G} (h : partner H ≤ partner K) : K ≤ H := by
  intro g hg
  rw [← forall_monoidHom_apply_eq_one_iff ℂ H]
  exact fun χ hχ => (mem K χ).mp (h ((mem H χ).mpr hχ)) g hg

theorem mirrors (G : Type*) [CommGroup G] [Finite G] :
    (∀ (H : Subgroup G) χ, χ ∈ partner H ↔ ∀ g ∈ H, χ g = 1) ∧
    (∀ H : Subgroup G, Nat.card (partner H) = Nat.card G / Nat.card H) ∧
    Function.Injective (partner (G := G)) :=
  ⟨mem,size,fun _ _ h => le_antisymm (separates h.ge) (separates h.le)⟩

abbrev ofSize (G : Type*) [CommGroup G] (d : ℕ) := {H : Subgroup G // Nat.card H = d}

lemma bound (G : Type*) [CommGroup G] [Finite G] (d : ℕ) :
    Nat.card (ofSize G d) ≤ Nat.card (ofSize G (Nat.card G / d)) := by
  let e := (monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some
  let f : ofSize G d → ofSize G (Nat.card G / d) := fun H =>
    ⟨e.mapSubgroup (partner H.val),by rw [Subgroup.card_mapSubgroup,size,H.property]⟩
  apply Nat.card_le_card_of_injective f
  intro H K eq
  exact Subtype.ext ((mirrors G).2.2 (e.mapSubgroup.injective (congrArg Subtype.val eq)))

theorem sizes (G : Type*) [CommGroup G] [Finite G] {d : ℕ} (hd : d ∣ Nat.card G) :
    Nat.card (ofSize G d) = Nat.card (ofSize G (Nat.card G / d)) := by
  have h := bound G (Nat.card G / d)
  rw [Nat.div_div_self hd Nat.card_pos.ne'] at h
  exact le_antisymm (bound G d) h
end
end Arche.Lessons.Astra.ClaimsForgetting1.Partners

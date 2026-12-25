import Arche.Lessons.CertFour.AbDual.AnnihilatorCount
import Arche.Lessons.CertFour.AbDual.DualGroup

namespace Arche.Lessons.CertFour.AbDual.SubgroupsAndQuotients
open Shared

/-- Source: `grp.abelian.subgroups-and-quotients-match.proof-from-types`. -/
theorem fromTypes (G : Type*) [CommGroup G] [Finite G] :
    (∀ H : Subgroup G, ∃ N : Subgroup G, Nonempty (H ≃* G ⧸ N)) ∧
      ∀ N : Subgroup G, ∃ H : Subgroup G, Nonempty ((G ⧸ N) ≃* H) := by
  constructor
  · intro H
    -- the elementary divisors of `H` are dominated by those of `G`
    obtain ⟨-, g, hg⟩ := Types.exists_maps G H fun p _ k =>
      Types.layer_le_of_injective H.subtype H.subtype_injective p (p ^ k)
    exact ⟨g.ker, ⟨(QuotientGroup.quotientKerEquivOfSurjective g hg).symm⟩⟩
  · intro N
    -- so are those of `G / N`
    obtain ⟨⟨f, hf⟩, -⟩ := Types.exists_maps G (G ⧸ N) fun p _ k =>
      Types.layer_le_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) p (p ^ k)
    exact ⟨f.range, ⟨MonoidHom.ofInjective hf⟩⟩

/-- The map `σ(H) = φ⁻¹(H^⊥)`. -/
def sigma {G : Type*} [CommGroup G] (φ : G ≃* Dual G) (H : Subgroup G) : Subgroup G :=
  (perp H).comap φ.toMonoidHom

variable {G : Type*} [CommGroup G] [Finite G] (φ : G ≃* Dual G)

theorem sigma_bijective : Function.Bijective (sigma φ) := by
  obtain ⟨-, -, ⟨-, -, h⟩, -⟩ := AnnihilatorCount.annihilatorCorrespondence G
  have h1 : Function.Bijective fun X : Subgroup (Dual G) => X.comap φ.toMonoidHom := by
    refine ⟨Subgroup.comap_injective φ.surjective, fun K => ⟨K.map φ.toMonoidHom, ?_⟩⟩
    exact Subgroup.comap_map_eq_self_of_injective φ.injective K
  exact h1.comp h

theorem sigma_antitone (H K : Subgroup G) : H ≤ K ↔ sigma φ K ≤ sigma φ H := by
  obtain ⟨-, -, -, h, -⟩ := AnnihilatorCount.annihilatorCorrespondence G
  rw [h H K]
  exact (Subgroup.comap_le_comap_of_surjective φ.surjective).symm

theorem sigma_equiv (H : Subgroup G) : Nonempty (sigma φ H ≃* G ⧸ H) := by
  obtain ⟨-, h, -⟩ := AnnihilatorCount.annihilatorCorrespondence G
  obtain ⟨e⟩ := (h H).1
  obtain ⟨⟨e'⟩, -⟩ := DualGroup.byFactors (G ⧸ H)
  let f : G →* Dual G := φ.toMonoidHom
  have hinj : Function.Injective f := φ.injective
  have hm : (sigma φ H).map f = perp H :=
    Subgroup.map_comap_eq_self_of_surjective φ.surjective _
  let e₀ : sigma φ H ≃* perp H :=
    ((sigma φ H).equivMapOfInjective f hinj).trans (MulEquiv.subgroupCongr hm)
  exact ⟨e₀.trans (e.trans e')⟩

theorem quotient_sigma_equiv (H : Subgroup G) : Nonempty ((G ⧸ sigma φ H) ≃* H) := by
  obtain ⟨-, h, -⟩ := AnnihilatorCount.annihilatorCorrespondence G
  obtain ⟨e⟩ := (h H).2.1
  obtain ⟨⟨e'⟩, -⟩ := DualGroup.byFactors H
  let f : G →* Dual G ⧸ perp H := (QuotientGroup.mk' (perp H)).comp φ.toMonoidHom
  have hf : Function.Surjective f := (QuotientGroup.mk'_surjective _).comp φ.surjective
  have hk : sigma φ H = f.ker := by
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    rfl
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hk).trans
    ((QuotientGroup.quotientKerEquivOfSurjective f hf).trans (e.trans e'))⟩

/-- Source: `grp.abelian.subgroups-and-quotients-match.proof-through-the-dual`. -/
theorem throughTheDual (G : Type*) [CommGroup G] [Finite G] :
    Nonempty (G ≃* Dual G) ∧
    (∀ φ : G ≃* Dual G, Function.Bijective (sigma φ) ∧
      (∀ H K : Subgroup G, H ≤ K ↔ sigma φ K ≤ sigma φ H) ∧
      ∀ H : Subgroup G, Nonempty (sigma φ H ≃* G ⧸ H) ∧ Nonempty ((G ⧸ sigma φ H) ≃* H)) ∧
    ((∀ N : Subgroup G, ∃ H : Subgroup G, Nonempty ((G ⧸ N) ≃* H)) ∧
      ∀ H : Subgroup G, ∃ N : Subgroup G, Nonempty (H ≃* G ⧸ N)) ∧
    (∀ (A : Type*) [Group A], Nat.card {H : Subgroup G // Nonempty (H ≃* A)} =
      Nat.card {K : Subgroup G // Nonempty ((G ⧸ K) ≃* A)}) ∧
    ∀ d : ℕ, d ∣ Nat.card G → Nat.card {H : Subgroup G // Nat.card H = d} =
      Nat.card {K : Subgroup G // K.index = d} := by
  obtain ⟨⟨φ'⟩, -⟩ := DualGroup.byFactors G
  let φ := φ'.symm
  let S : Subgroup G ≃ Subgroup G := Equiv.ofBijective _ (sigma_bijective φ)
  refine ⟨⟨φ⟩, fun φ => ⟨sigma_bijective φ, sigma_antitone φ,
    fun H => ⟨sigma_equiv φ H, quotient_sigma_equiv φ H⟩⟩, ⟨fun N => ?_, fun H => ?_⟩, ?_, ?_⟩
  · obtain ⟨e⟩ := sigma_equiv φ N
    exact ⟨sigma φ N, ⟨e.symm⟩⟩
  · obtain ⟨e⟩ := quotient_sigma_equiv φ H
    exact ⟨sigma φ H, ⟨e.symm⟩⟩
  · intro A _
    refine Nat.card_congr (S.subtypeEquiv fun H => ?_)
    obtain ⟨e⟩ := quotient_sigma_equiv φ H
    exact ⟨fun ⟨a⟩ => ⟨e.trans a⟩, fun ⟨a⟩ => ⟨e.symm.trans a⟩⟩
  · intro d _
    refine Nat.card_congr (S.subtypeEquiv fun H => ?_)
    obtain ⟨e⟩ := quotient_sigma_equiv φ H
    change Nat.card H = d ↔ (sigma φ H).index = d
    rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv]

end Arche.Lessons.CertFour.AbDual.SubgroupsAndQuotients

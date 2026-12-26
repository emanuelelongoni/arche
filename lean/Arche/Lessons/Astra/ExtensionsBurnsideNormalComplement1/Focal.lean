import Mathlib.GroupTheory.Focal
import Mathlib.GroupTheory.Abelianization.Defs

namespace Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Focal

open Subgroup MonoidHom
open scoped IsMulCommutative commutatorElement

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G)

omit [Finite G] hp in
theorem generators :
    P.focalSubgroupOf = closure {z : P | ∃ x y : P, ∃ g : G,
      (y : G) = g * x * g⁻¹ ∧ z = x⁻¹ * y} := by
  rw [focalSubgroupOf_eq_closure]
  congr 1
  ext z
  constructor
  · rintro ⟨x,hx,u,he⟩
    refine ⟨(⟨x,hx⟩ : P)⁻¹, (⟨x,hx⟩ : P)⁻¹ * z, u, ?_, by group⟩
    change x⁻¹ * (z : G) = u * x⁻¹ * u⁻¹
    rw [he, commutatorElement_def]
    group
  · rintro ⟨x,y,g,hy,rfl⟩
    exact ⟨_, P.inv_mem x.property, g, by
      change (x : G)⁻¹ * (y : G) = ⁅(x : G)⁻¹, g⁆
      rw [hy, commutatorElement_def]
      group⟩

set_option maxHeartbeats 650000 in
theorem certificate {A : Type*} [CommGroup A] (φ : P →* A) (hf : Group.IsAbelianization φ) :
    let V := transfer φ
    let W := V.domRestrict (P : Subgroup G)
    _root_.commutator P ≤ P.focalSubgroupOf ∧
    P.focalSubgroupOf.Normal ∧ IsMulCommutative (P ⧸ P.focalSubgroupOf) ∧
    (∀ x y : P, φ y = V x → (x ^ P.index)⁻¹ * y ∈ P.focalSubgroupOf) ∧
    P.focalSubgroupOf = (_root_.commutator G).subgroupOf P ∧
    P.focalSubgroupOf = W.ker ∧ V.range = W.range ∧
    Nonempty (V.range ≃* (P ⧸ P.focalSubgroupOf)) := by
  classical
  let V := transfer φ
  let W := V.domRestrict (P : Subgroup G)
  have hc := P.commutator_le_focalSubgroupOf
  have hn := Subgroup.Normal.of_commutator_le _ hc
  refine ⟨hc, hn, Normal.quotient_commutative_iff_commutator_le.mpr hc, ?_⟩
  let q := QuotientGroup.mk' P.focalSubgroupOf
  have modF (x : P) : hf.lift q (V x) = q x ^ P.index := by
    let _ : Fintype (Quotient (MulAction.orbitRel (zpowers (x : G)) (G ⧸ (P : Subgroup G)))) :=
      Fintype.ofFinite _
    unfold V
    rw [transfer_eq_prod_quotient_orbitRel_zpowers_quot, map_prod,
      index_eq_sum_minimalPeriod (P : Subgroup G) x, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [hf.lift_apply_apply, ← map_pow]
    apply focalSubgroupOf.mk'_conj_eq (P : Subgroup G)
  have reps (x y : P) (h : φ y = V x) : (x ^ P.index)⁻¹ * y ∈ P.focalSubgroupOf := by
    apply QuotientGroup.eq.mp
    change q (x ^ P.index) = q y
    rw [map_pow, ← modF, ← h, hf.lift_apply_apply]
  have h1 : P.focalSubgroupOf ≤ (_root_.commutator G).subgroupOf P :=
    fun _ h => P.focalSubgroup_le_commutator h
  have h2 : (_root_.commutator G).subgroupOf P ≤ W.ker :=
    fun _ h => Group.Abelianization.commutator_le_ker V h
  have cop : (Nat.card P).Coprime P.index := by
    obtain ⟨a,ha⟩ := IsPGroup.iff_card.mp P.isPGroup
    rw [ha]
    exact (hp.out.coprime_iff_not_dvd.mpr P.not_dvd_index).pow_left _
  have h3 : W.ker ≤ P.focalSubgroupOf := by
    intro x hx
    have h : V x = 1 := hx
    have hpow : q x ^ P.index = 1 := by rw [← modF, h, map_one]
    have ho := Nat.eq_one_of_dvd_coprimes cop
      ((orderOf_dvd_natCard (q x)).trans (card_dvd_of_surjective (QuotientGroup.mk'_surjective P.focalSubgroupOf)))
      (orderOf_dvd_of_pow_eq_one hpow)
    exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp ho)
  have hk := le_antisymm (h1.trans h2) h3
  have him : V.range = W.range := by
    have hd : W.range.relIndex V.range ∣ P.index := by
      rw [← index_comap]
      exact index_dvd_of_le (show (P : Subgroup G) ≤ W.range.comap V from
        fun x hx => ⟨⟨x,hx⟩, rfl⟩)
    have hd' := (W.range.relIndex_dvd_card V.range).trans
      (V.range.card_subgroup_dvd_card.trans (card_dvd_of_surjective hf.surjective))
    exact le_antisymm (relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes cop hd' hd))
      (by rintro _ ⟨x,rfl⟩; exact ⟨x,rfl⟩)
  refine ⟨reps, le_antisymm h1 (h2.trans h3), hk, him, ?_⟩
  rw [him]
  exact ⟨(QuotientGroup.quotientKerEquivRange W).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hk.symm)⟩

end Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Focal

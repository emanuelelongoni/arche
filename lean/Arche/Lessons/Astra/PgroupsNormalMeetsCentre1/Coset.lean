import Arche.Lessons.Astra.PgroupsNormalMeetsCentre1.Prime
import Mathlib
import Arche.Lessons.PGroups.PCentre

namespace Arche.Lessons.Astra.PgroupsNormalMeetsCentre1.Coset

open Subgroup
universe u

theorem coset
    (G : Type u) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (h : IsPGroup p G)
    (N : Subgroup G) [N.Normal] (hc : Nat.card N = p^2) :
    IsMulCommutative N ∧
    ((centralizer (N : Set G)).index = 1 ∨ (centralizer (N : Set G)).index = p) ∧
    ((centralizer (N : Set G)).index = 1 ↔ N ≤ center G) := by
  have hp : p.Prime := Fact.out
  have iff1 : (centralizer (N : Set G)).index = 1 ↔ N ≤ center G := by
    rw [index_eq_one, centralizer_eq_top_iff_subset]
    rfl
  by_cases hN : N ≤ center G
  · exact ⟨le_centralizer_iff_isMulCommutative.mp (hN.trans (center_le_centralizer _)),
      Or.inl (iff1.mpr hN), iff1⟩
  let Z := N ⊓ center G
  have le : Z ≤ N := inf_le_left
  have cent : Z ≤ center G := inf_le_right
  have nz : N ≠ ⊥ := N.one_lt_card_iff_ne_bot.mp (by rw [hc]; exact one_lt_pow₀ hp.one_lt (by decide))
  obtain ⟨_,hG⟩ := IsPGroup.iff_card.mp h
  have ne : Z ≠ ⊥ := (Arche.Lessons.PGroups.PCentre.normalFixed hG N nz).2.2
  have lt : Z < N := lt_of_le_not_ge le (fun he => hN (he.trans cent))
  have card : Nat.card Z = p := by
    obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp (h.to_subgroup Z)
    have lo := Z.one_lt_card_iff_ne_bot.mpr ne
    have hi := Subgroup.card_lt_of_lt lt
    rw [hk, hc, Nat.pow_lt_pow_iff_right hp.one_lt] at hi
    rw [hk] at lo
    have : k ≠ 0 := fun eq => by simp [eq] at lo
    rw [hk, show k = 1 by omega, pow_one]
  obtain ⟨y,hy,hyz⟩ := Set.not_subset.mp (show ¬(N : Set G) ⊆ Z from lt.not_ge)
  let S := (Z : Set G) ∪ {y}
  have gen : Subgroup.closure S = N := by
    have sub : Subgroup.closure S ≤ N :=
      (closure_le _).mpr (Set.union_subset le (Set.singleton_subset_iff.mpr hy))
    have larger : Z < Subgroup.closure S := lt_of_le_not_ge
      (fun _ hx => subset_closure (Or.inl hx)) (fun e => hyz (e (subset_closure (Or.inr rfl))))
    obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp (h.to_subgroup (Subgroup.closure S))
    have hlt := Subgroup.card_lt_of_lt larger
    rw [card, hk] at hlt
    have big : 1 < k := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (by simpa using hlt)
    apply Subgroup.eq_of_le_of_card_ge sub
    rw [hk, hc, Nat.pow_le_pow_iff_right hp.one_lt]
    exact big
  have eq : centralizer (N : Set G) = centralizer {y} := by
    rw [← gen, centralizer_closure]
    refine le_antisymm (centralizer_le Set.subset_union_right) ?_
    intro x hx
    apply mem_centralizer_iff.mpr
    rintro z (hz|hz)
    · exact (mem_center_iff.mp (cent hz) x).symm
    · exact mem_centralizer_iff.mp hx z hz
  have ab : IsMulCommutative N := by
    apply le_centralizer_iff_isMulCommutative.mp
    rw [eq, ← gen]
    apply (closure_le _).mpr
    exact Set.union_subset (cent.trans (center_le_centralizer _))
      (Set.singleton_subset_iff.mpr (mem_centralizer_singleton_iff.mpr (Commute.refl y)))
  refine ⟨ab, Or.inr ?_, iff1⟩
  let q := QuotientGroup.mk' Z
  have cq : Nat.card (N.map q) = p := by
    have hmul := Z.relIndex_mul_card N
    rw [inf_eq_left.mpr le, card, hc, sq] at hmul
    rw [← relIndex_ker, show q.ker = Z from QuotientGroup.ker_mk' Z]
    exact Nat.mul_right_cancel hp.pos hmul
  have qn : (N.map q).Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective Z)
  have cy := Prime.intersection _ p (h.to_quotient Z) (N.map q) cq (show q y ∈ N.map q from ⟨y,hy,rfl⟩)
  have sub : conjugatesOf y ⊆ (fun z => y*z) '' (Z : Set G) := by
    intro x hx
    obtain ⟨g,rfl⟩ := isConj_iff.mp hx
    refine ⟨y⁻¹ * (g*y*g⁻¹), QuotientGroup.eq.mp ?_, mul_inv_cancel_left _ _⟩
    change q y = q (g*y*g⁻¹)
    rw [map_mul, map_mul, map_inv, mem_center_iff.mp cy, mul_inv_cancel_right]
  have ub : (centralizer (N : Set G)).index ≤ p := by
    rw [eq, index_centralizer_eq_ncard]
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_image_le).trans (le_of_eq card))
  obtain ⟨k,hk⟩ := h.index (centralizer (N : Set G))
  have hne := mt iff1.mp hN
  rw [hk] at ub hne ⊢
  have small : k ≤ 1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp (by simpa using ub)
  have : k ≠ 0 := fun e => hne (by rw [e,pow_zero])
  rw [show k = 1 by omega,pow_one]

end Arche.Lessons.Astra.PgroupsNormalMeetsCentre1.Coset

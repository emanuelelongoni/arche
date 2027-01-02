import Mathlib
import Arche.Lessons.Astra.PgroupsSubgroupsOfEveryOrder1.Orders

namespace Arche.Lessons.Astra.PgroupsGrpPgroups1.Fourth

open Subgroup
universe u

private theorem coset
    (orderP : ∀ (G : Type u) [Group G] [Finite G] (p : ℕ) [Fact p.Prime],
      IsPGroup p G → ∀ (N : Subgroup G) [N.Normal], Nat.card N = p → N ≤ center G)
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
  have cy := orderP _ p (h.to_quotient Z) (N.map q) cq (show q y ∈ N.map q from ⟨y,hy,rfl⟩)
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

private theorem orderP (G : Type u) [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (h : IsPGroup p G) (N : Subgroup G) [N.Normal] (hc : Nat.card N = p) : N ≤ center G := by
  have hp : p.Prime := Fact.out
  obtain ⟨_,hG⟩ := IsPGroup.iff_card.mp h
  have nz := N.one_lt_card_iff_ne_bot.mp (by rw [hc]; exact hp.one_lt)
  have hle := (Arche.Lessons.PGroups.PCentre.normalFixed hG N nz).2.1
  exact inf_eq_left.mp (Subgroup.eq_of_le_of_card_ge inf_le_left (hc ▸ hle))

theorem fourth {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (size : Nat.card G = p^4) :
    ∃ A : Subgroup G, Nat.card A = p^3 ∧ IsMulCommutative A := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (size ▸ pow_ne_zero _ hp.ne_zero)
  obtain ⟨N, hn, n⟩ := (Arche.Lessons.Astra.PgroupsSubgroupsOfEveryOrder1.Orders.quotientByCentralElement
    hp size).1 2 (by decide)
  obtain ⟨ab, idx, _⟩ := coset orderP G p (IsPGroup.of_card size) N n
  let C := centralizer (N : Set G)
  have sub : N ≤ C := le_centralizer_iff_isMulCommutative.mpr ab
  have chooseA : ∃ A : Subgroup G, N ≤ A ∧ A ≤ C ∧ Nat.card A = p^3 := by
    rcases idx with h | h
    · have cq := N.card_eq_card_quotient_mul_card_subgroup
      rw [size,n,show p^4 = p^2 * p^2 by ring] at cq
      have cq' : Nat.card (G ⧸ N) = p^2 := Nat.mul_right_cancel (pow_pos hp.pos 2) cq.symm
      obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ N) p
        (by rw [cq']; exact dvd_pow_self _ (by decide))
      let V := zpowers x
      let A := V.comap (QuotientGroup.mk' N)
      refine ⟨A, ?_, by change A ≤ centralizer _; rw [index_eq_one.mp h]; exact le_top, ?_⟩
      · intro y hy
        rw [show A = V.comap (QuotientGroup.mk' N) from rfl, mem_comap,
          QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff y).mpr hy]
        exact V.one_mem
      · have card : Nat.card A = Nat.card N * Nat.card V :=
          (Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet N (V : Set (G ⧸ N)))).trans
            (Nat.card_prod _ _)
        rw [card, n, show Nat.card V = p from (Nat.card_zpowers x).trans hx, pow_succ p 2]
    · have eq := C.card_mul_index
      change C.index = p at h
      rw [h,size,pow_succ p 3] at eq
      exact ⟨C,sub,le_rfl,Nat.mul_right_cancel hp.pos eq⟩
  obtain ⟨A,na,ac,card⟩ := chooseA
  refine ⟨A,card,?_⟩
  let L := N.subgroupOf A
  have cent : L ≤ center A := by
    intro x hx
    apply mem_center_iff.mpr
    intro y
    exact Subtype.ext (mem_centralizer_iff.mp (ac y.property) x.val hx).symm
  have norm : L.Normal := normal_of_le_center cent
  have lc : Nat.card L = p^2 :=
    (Nat.card_congr (subgroupOfEquivOfLe na).toEquiv).trans n
  have cyc : IsCyclic (A ⧸ L) := isCyclic_of_prime_card (p := p) (by
    have eq := L.card_eq_card_quotient_mul_card_subgroup
    rw [card, lc, show p^3 = p * p^2 by ring] at eq
    exact Nat.mul_right_cancel (pow_pos hp.pos 2) eq.symm)
  have centre : IsCyclic (A ⧸ center A) :=
    isCyclic_of_surjective (QuotientGroup.map L (center A) (MonoidHom.id A) cent)
      (QuotientGroup.map_surjective_of_surjective L (center A) (MonoidHom.id A)
        (QuotientGroup.mk'_surjective (center A)) cent)
  exact isMulCommutative_of_isCyclic_quotient_center_self A

end Arche.Lessons.Astra.PgroupsGrpPgroups1.Fourth

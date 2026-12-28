import Arche.Lessons.Catalogue.Sylow.FrattiniArgument
import Mathlib.Tactic

/-! # Sylow subgroups of a normal subgroup, by an index and by maximality with conjugacy -/

namespace Arche.Lessons.Catalogue.Sylow.NormalSubgroupInheritance

open Subgroup
open scoped Pointwise
open Arche.Lessons.Catalogue.Sylow.FrattiniArgument (up)

variable {G : Type*} [Group G] {p : ℕ}

/-- The conclusion of the theorem on Sylow subgroups of a normal subgroup. -/
structure Inheritance (N : Subgroup G) (P : Sylow p G) : Prop where
  /-- (a) `P ∩ N` is a Sylow `p`-subgroup of `N`. -/
  inter : ∃ S : Sylow p N, up S.toSubgroup = P.toSubgroup ⊓ N
  /-- (b) A Sylow `p`-subgroup `Q` of `N` lies in some Sylow `p`-subgroup of `G`. -/
  contained : ∀ Q : Sylow p N, ∃ P' : Sylow p G, up Q.toSubgroup ≤ P'.toSubgroup
  /-- (b) `Q = P' ∩ N` for every Sylow `p`-subgroup `P'` of `G` containing `Q`. -/
  recovered : ∀ (Q : Sylow p N) (P' : Sylow p G), up Q.toSubgroup ≤ P'.toSubgroup →
    up Q.toSubgroup = P'.toSubgroup ⊓ N
  /-- (c) `n_p(N)` divides `n_p(G)`. -/
  divides : Nat.card (Sylow p N) ∣ Nat.card (Sylow p G)
  /-- (c) The index below is that of a subgroup: `N_G(P) ≤ N_G(P ∩ N)`. -/
  normalisers : normalizer (P.toSubgroup : Set G) ≤
    normalizer ((P.toSubgroup ⊓ N : Subgroup G) : Set G)
  /-- (c) `n_p(G) = n_p(N) [N_G(P ∩ N) : N_G(P)]`. -/
  count : Nat.card (Sylow p G) = Nat.card (Sylow p N) *
    (normalizer (P.toSubgroup : Set G)).relIndex
      (normalizer ((P.toSubgroup ⊓ N : Subgroup G) : Set G))

lemma up_le (N : Subgroup G) (Q : Subgroup N) : up Q ≤ N := map_subtype_le Q

lemma up_subgroupOf (H N : Subgroup G) : up (H.subgroupOf N) = H ⊓ N :=
  subgroupOf_map_subtype H N

/-- Conjugation respects intersections, and `N` is normal. -/
lemma conj_inf (N : Subgroup G) [N.Normal] (H : Subgroup G) (g : G) :
    (H ⊓ N).map (MulAut.conj g).toMonoidHom = H.map (MulAut.conj g).toMonoidHom ⊓ N := by
  rw [map_inf _ _ _ (MulAut.conj g).injective]
  congr 1
  exact normal_iff_map_conj_eq.mp ‹_› g

lemma normaliser_le (N : Subgroup G) [N.Normal] (H : Subgroup G) :
    normalizer (H : Set G) ≤ normalizer ((H ⊓ N : Subgroup G) : Set G) := by
  intro g hg
  have h := mem_normalizer_iff_map_conj_eq.mp hg
  exact mem_normalizer_iff_map_conj_eq.mpr ((conj_inf N H g).trans (by
    rw [show H.map (MulAut.conj g).toMonoidHom = H from h]))

variable [Finite G]

/-- Part (c), from part (a), the Frattini argument and the counting theorem. -/
lemma count_of_inter (hp : p.Prime) (N : Subgroup G) [N.Normal] (P : Sylow p G)
    (a : ∃ S : Sylow p N, up S.toSubgroup = P.toSubgroup ⊓ N) :
    Nat.card (Sylow p G) = Nat.card (Sylow p N) *
      (normalizer (P.toSubgroup : Set G)).relIndex
        (normalizer ((P.toSubgroup ⊓ N : Subgroup G) : Set G)) := by
  have := Fact.mk hp
  obtain ⟨S, hS⟩ := a
  have hN := (Arche.Lessons.Catalogue.Sylow.FrattiniArgument.by_conjugating_back hp S).count
  rw [hS] at hN
  rw [hN, P.card_eq_index_normalizer, mul_comm]
  exact (relIndex_mul_index (normaliser_le N P.toSubgroup)).symm

/-- `[N : P ∩ N] = [PN : P]`, by the product formula. -/
lemma index_inter (N : Subgroup G) [N.Normal] (P : Subgroup G) :
    (P ⊓ N).relIndex N = P.relIndex (P ⊔ N) := by
  have formula := Arche.Lessons.Sylow.ConjugateAndCounted.productCard P N
  rw [← mul_normal P N] at formula
  have h1 := relIndex_mul_card (P ⊓ N) N
  have h2 := relIndex_mul_card P (P ⊔ N)
  rw [inf_eq_left.mpr (inf_le_right : P ⊓ N ≤ N)] at h1
  rw [inf_eq_left.mpr (le_sup_left : P ≤ P ⊔ N)] at h2
  change Nat.card (P ⊔ N : Subgroup G) * _ = _ at formula
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.card_pos (α := P))
    (Nat.card_pos (α := (P ⊓ N : Subgroup G))))
  calc (P ⊓ N).relIndex N * (Nat.card P * Nat.card (P ⊓ N : Subgroup G))
      = Nat.card P * ((P ⊓ N).relIndex N * Nat.card (P ⊓ N : Subgroup G)) := by ring
    _ = P.relIndex (P ⊔ N) * Nat.card P * Nat.card (P ⊓ N : Subgroup G) := by
      rw [h1, h2, formula]
    _ = _ := by ring

/-- Part (a) by the index: `[N : P ∩ N] = [PN : P]` divides `[G : P]`. -/
lemma inter_by_index (hp : p.Prime) (N : Subgroup G) [N.Normal] (P : Sylow p G) :
    ∃ S : Sylow p N, up S.toSubgroup = P.toSubgroup ⊓ N := by
  have := Fact.mk hp
  have hd : (P.toSubgroup.subgroupOf N).index ∣ P.toSubgroup.index := by
    change P.toSubgroup.relIndex N ∣ _
    rw [← inf_relIndex_right, index_inter]
    exact relIndex_dvd_index_of_le le_sup_left
  have hP : IsPGroup p (P.toSubgroup.subgroupOf N) :=
    P.isPGroup.comap_of_injective N.subtype N.subtype_injective
  exact ⟨hP.toSylow fun h => P.not_dvd_index (h.trans hd), up_subgroupOf _ _⟩

omit [Finite G] in
lemma exists_above (N : Subgroup G) (Q : Sylow p N) :
    ∃ P' : Sylow p G, up Q.toSubgroup ≤ P'.toSubgroup :=
  (Q.isPGroup.map N.subtype).exists_le_sylow

/-- Atom: `grp.sylow.sylow-of-normal-subgroup.proof-index-count`. -/
theorem by_index (hp : p.Prime) (N : Subgroup G) [N.Normal] (P : Sylow p G) :
    Inheritance N P := by
  have := Fact.mk hp
  have a := inter_by_index hp N
  refine ⟨a P, exists_above N, fun Q P' h => ?_, ⟨_, count_of_inter hp N P (a P)⟩,
    normaliser_le N _, count_of_inter hp N P (a P)⟩
  -- `P' ∩ N` is a Sylow subgroup of `N`, so it has the order of `Q`
  obtain ⟨S, hS⟩ := a P'
  have same : Nat.card Q = Nat.card S := by
    rw [Q.card_eq_multiplicity, S.card_eq_multiplicity]
  have cq : Nat.card (up Q.toSubgroup) = Nat.card Q :=
    card_map_of_injective N.subtype_injective
  have cs : Nat.card (up S.toSubgroup) = Nat.card S :=
    card_map_of_injective N.subtype_injective
  exact eq_of_le_of_card_ge (le_inf h (up_le N _)) (by rw [← hS, cs, cq, same])

omit [Finite G] in
/-- Part (b) by maximality alone; here `N` may be any subgroup. -/
theorem recovered_by_maximality (N : Subgroup G) (Q : Sylow p N) (P' : Sylow p G)
    (h : up Q.toSubgroup ≤ P'.toSubgroup) : up Q.toSubgroup = P'.toSubgroup ⊓ N := by
  have hP : IsPGroup p (P'.toSubgroup.subgroupOf N) :=
    P'.isPGroup.comap_of_injective N.subtype N.subtype_injective
  have e : P'.toSubgroup.subgroupOf N = Q.toSubgroup :=
    (Q.maximal_isPGroup.eq_of_le hP (map_le_iff_le_comap.mp h)).symm
  rw [← e, up_subgroupOf]

/-- Atom: `grp.sylow.sylow-of-normal-subgroup.proof-maximality-and-conjugacy`. -/
theorem by_maximality (hp : p.Prime) (N : Subgroup G) [N.Normal] (P : Sylow p G) :
    Inheritance N P := by
  have := Fact.mk hp
  have a : ∃ S : Sylow p N, up S.toSubgroup = P.toSubgroup ⊓ N := by
    obtain ⟨Q⟩ : Nonempty (Sylow p N) := inferInstance
    obtain ⟨P', hP'⟩ := exists_above N Q
    have hQ := recovered_by_maximality N Q P' hP'
    obtain ⟨g, hg⟩ := Arche.Lessons.Sylow.ConjugateAndCounted.conjugacy P' P
    -- conjugation by `g` is an automorphism of `N`
    refine ⟨(MulAut.conjNormal g : MulAut N) • Q, ?_⟩
    have e : up ((MulAut.conjNormal g : MulAut N) • Q).toSubgroup =
        (up Q.toSubgroup).map (MulAut.conj g).toMonoidHom :=
      Arche.Lessons.Catalogue.Sylow.FrattiniArgument.up_smul g Q
    rw [e, hQ, conj_inf, hg]
    rfl
  exact ⟨a, exists_above N, recovered_by_maximality N, ⟨_, count_of_inter hp N P a⟩,
    normaliser_le N _, count_of_inter hp N P a⟩

end Arche.Lessons.Catalogue.Sylow.NormalSubgroupInheritance

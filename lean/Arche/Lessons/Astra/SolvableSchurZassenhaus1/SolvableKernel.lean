import Arche.Lessons.Solvable.HallInduction
import Arche.Lessons.Solvable.AbelianNormalInside

namespace Arche.Lessons.Astra.SolvableSchurZassenhaus1.SolvableKernel

open Subgroup Arche.Lessons.Solvable.ClimbAChiefSeries
open Arche.Lessons.Solvable.AbelianNormalInside Arche.Lessons.Solvable.HallInduction

private lemma byOrder {G : Type*} [Group G] [Finite G] {N H : Subgroup G}
    (hc : (Nat.card N).Coprime N.index) (he : Nat.card H = N.index) :
    N.IsComplement' H :=
  isComplement'_of_coprime (by rw [he, N.card_mul_index]) (by rwa [he])

theorem kernel {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    [Group.IsSolvable N] (hc : (Nat.card N).Coprime N.index) (H K : Subgroup G)
    (hH : N.IsComplement' H) (hK : N.IsComplement' K) : ∃ g : G, conj g H = K := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  subst hn
  by_cases ab : IsMulCommutative N
  · exact (abelianCase N hc).2 H K hH hK
  have ne : N ≠ ⊥ := by
    rintro rfl
    exact ab inferInstance
  -- Use the last nontrivial derived term of N.
  obtain ⟨A, le, nz, comm, norm, _⟩ := of_solvable_normal N inferInstance inferInstance ne
  let f := QuotientGroup.mk' A
  have onto := QuotientGroup.mk'_surjective A
  have small : Nat.card (G ⧸ A) < Nat.card G := by
    rw [← A.card_mul_index]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero FiniteIndex.index_ne_zero)
      (A.one_lt_card_iff_ne_bot.mpr nz)
  have nn : (N.map f).Normal := Normal.map inferInstance f onto
  have sn : Group.IsSolvable (N.map f) :=
    Group.isSolvable_of_surjective (f.subgroupMap_surjective N)
  have ix : (N.map f).index = N.index :=
    index_map_eq N onto (by rw [QuotientGroup.ker_mk']; exact le)
  have co : (Nat.card (N.map f)).Coprime (N.map f).index := by
    rw [ix]
    exact hc.of_dvd_left (N.card_map_dvd f)
  -- A intersects each complement trivially, so both retain their orders.
  have size (B : Subgroup G) (hb : N.IsComplement' B) : Nat.card (B.map f) = N.index := by
    rw [← relIndex_ker, QuotientGroup.ker_mk', relIndex,
      subgroupOf_eq_bot.mpr (hb.disjoint.mono_left le), index_bot, hb.symm.index_eq_card]
  obtain ⟨q, hq⟩ := ih _ small (N.map f) co (H.map f) (K.map f)
    (byOrder co ((size H hH).trans ix.symm)) (byOrder co ((size K hK).trans ix.symm)) rfl
  obtain ⟨g, rfl⟩ := onto q
  have eq : (conj g H).map f = K.map f := by
    rw [← hq, conj, conj, Subgroup.map_map, Subgroup.map_map]
    congr 1
  -- The preimage KA contains both K and gHg⁻¹.
  let L := (K.map f).comap f
  have h1 : conj g H ≤ L := ((conj g H).le_comap_map f).trans (comap_mono eq.le)
  have h2 : K ≤ L := K.le_comap_map f
  have h3 : A ≤ L := by
    rw [← QuotientGroup.ker_mk' A]
    exact ker_le_comap _ _
  have ixL : (A.subgroupOf L).index = N.index :=
    (relIndex_preimage A (K.map f)).trans (size K hK)
  have coL : (Nat.card (A.subgroupOf L)).Coprime (A.subgroupOf L).index := by
    rw [ixL, Nat.card_congr (subgroupOfEquivOfLe h3).toEquiv]
    exact hc.of_dvd_left (card_dvd_of_le le)
  have abL : IsMulCommutative (A.subgroupOf L) :=
    ⟨⟨fun a b => Subtype.ext (Subtype.ext (comm _ a.2 _ b.2))⟩⟩
  obtain ⟨l, hl⟩ := (abelianCase (A.subgroupOf L) coL).2
    ((conj g H).subgroupOf L) (K.subgroupOf L)
    (byOrder coL (by rw [Nat.card_congr (subgroupOfEquivOfLe h1).toEquiv,
      card_conj, ixL, hH.symm.index_eq_card]))
    (byOrder coL (by rw [Nat.card_congr (subgroupOfEquivOfLe h2).toEquiv,
      ixL, hK.symm.index_eq_card]))
  refine ⟨l * g, ?_⟩
  rw [← conj_conj]
  have lift := congrArg (Subgroup.map L.subtype) hl
  rw [subgroupOf_map_subtype, inf_eq_left.mpr h2] at lift
  refine Eq.trans ?_ lift
  have emb : conj g H = ((conj g H).subgroupOf L).map L.subtype := by
    rw [subgroupOf_map_subtype, inf_eq_left.mpr h1]
  refine (congrArg (conj (l : G)) emb).trans ?_
  rw [conj, conj, Subgroup.map_map, Subgroup.map_map]
  rfl

end Arche.Lessons.Astra.SolvableSchurZassenhaus1.SolvableKernel

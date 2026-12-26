import Arche.Lessons.Astra.SolvableSchurZassenhaus1.SolvableKernel
import Arche.Lessons.Solvable.HallInduction


namespace Arche.Lessons.Astra.SolvableSchurZassenhaus1.Conjugacy

open Subgroup Arche.Lessons.Solvable Arche.Lessons.Solvable.ClimbAChiefSeries
open Arche.Lessons.Solvable.HallInduction
open HallSubgroupsInherited (card_mul_relIndex index_eq)
universe u

-- Induct with the primes of the complement fixed. Its existence is input throughout.
private theorem quotientCase (π : Set ℕ) {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [Group.IsSolvable (G ⧸ N)]
    (hn : IsHall πᶜ N) (ex : ∃ H : Subgroup G, IsHall π H) : Good π G := by
  induction e : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  subst e
  refine ⟨ex, fun H K hH hK => ?_⟩
  by_cases full : N = ⊤
  · have triviality (U : Subgroup G) (hu : IsHall π U) : U = ⊥ := by
      by_contra hu'
      obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (U.one_lt_card_iff_ne_bot.mpr hu').ne'
      exact hn.1 r hr (by rw [full, card_top]; exact hd.trans (card_subgroup_dvd_card U))
        (hu.1 r hr hd)
    rw [triviality H hH, triviality K hK]
    exact ⟨1, Subgroup.map_bot _⟩
  have : Nontrivial (G ⧸ N) := QuotientGroup.nontrivial_iff.mpr full
  obtain ⟨B, -, nb, bne, bmin⟩ := Arche.Lessons.Nilpotent.FittingSolvable.minimalNormalBelow
    (⊤ : Subgroup (G ⧸ N)) inferInstance top_ne_bot
  obtain ⟨-, q, k, hq, cb, hk⟩ :=
    Arche.Lessons.Nilpotent.FittingSolvable.minimalNormalOfSolvable B nb bne bmin
  let M := B.comap (QuotientGroup.mk' N)
  have : M.Normal := nb.comap _
  have sub : N ≤ M := by
    conv_lhs => rw [← QuotientGroup.ker_mk' N]
    exact ker_le_comap _ _
  have cm : Nat.card M = Nat.card N * q ^ k := by
    rw [← card_mul_relIndex sub, ← cb, relIndex_preimage]
  have qp : q ∈ π := by
    by_contra h
    exact hn.2 q hq ((cb ▸ dvd_pow_self q hk.ne' : q ∣ Nat.card B).trans
      (card_subgroup_dvd_card B)) h
  have : Fact q.Prime := ⟨hq⟩
  -- In M the intersection is a q-group with index prime to q.
  have trace (U : Subgroup G) (hu : IsHall π U) :
      IsPGroup q (U.subgroupOf M) ∧ ¬ q ∣ (U.subgroupOf M).index := by
    have co : (Nat.card (U.subgroupOf M)).Coprime (Nat.card N) :=
      Nat.coprime_of_dvd fun r hr d d' => hn.1 r hr d' (hu.1 r hr
        (d.trans (card_comap_dvd_of_injective U M.subtype M.subtype_injective)))
    have d := card_subgroup_dvd_card (U.subgroupOf M)
    rw [cm] at d
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hq).mp (co.dvd_of_dvd_mul_left d)
    exact ⟨IsPGroup.of_card hj, fun h => hu.2 q hq (h.trans (Dvd.intro _ (index_eq U M))) qp⟩
  obtain ⟨ph, ih'⟩ := trace H hH
  obtain ⟨pk, ik⟩ := trace K hK
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq M (ph.toSylow ih') (pk.toSylow ik)
  let J := conj (a : G) H
  have hj : IsHall π J := hH.of_card_eq (card_conj _ _)
  let R := K ⊓ M
  have same : J ⊓ M = R := by
    have eq : (H.subgroupOf M).map (MulAut.conj a).toMonoidHom = K.subgroupOf M :=
      congrArg (fun S : Sylow q M => (S : Subgroup M)) ha
    have fixed : conj (a : G) M = M := Normal.map_conj_eq M _
    calc
      _ = conj (a : G) (H ⊓ M) := by
        rw [show conj (a : G) (H ⊓ M) = J ⊓ conj (a : G) M from
          map_inf _ _ _ (MulAut.conj (a : G)).injective, fixed]
      _ = ((H.subgroupOf M).map (MulAut.conj a).toMonoidHom).map M.subtype := by
        rw [← subgroupOf_map_subtype, conj, Subgroup.map_map, Subgroup.map_map]
        rfl
      _ = R := by rw [eq, subgroupOf_map_subtype]
  have rn : R ≠ ⊥ := by
    intro hr
    have t : K.subgroupOf M = ⊥ := subgroupOf_eq_bot.mpr (disjoint_iff.mpr hr)
    rw [t, index_bot, cm] at ik
    exact ik ((dvd_pow_self q hk.ne').trans (dvd_mul_left _ _))
  let L := normalizer (R : Set G)
  have norm (U : Subgroup G) (hu : U ⊓ M = R) : U ≤ L := by
    unfold L
    rw [← hu, inf_comm]
    exact normal_subgroupOf_iff_le_normalizer_inf.mp inferInstance
  have jl := norm J same
  have kl := norm K rfl
  suffices ∃ g : G, conj g J = K by
    obtain ⟨g, hg⟩ := this
    exact ⟨g * a, (conj_conj g a H).symm.trans hg⟩
  by_cases whole : L = ⊤
  · have : R.Normal := normalizer_eq_top_iff.mp whole
    let f := QuotientGroup.mk' R
    have fs := QuotientGroup.mk'_surjective R
    have : (N.map f).Normal := Subgroup.Normal.map inferInstance f fs
    have : Group.IsSolvable ((G ⧸ R) ⧸ N.map f) :=
      Group.isSolvable_of_surjective (QuotientGroup.map_surjective_of_surjective N (N.map f)
        f ((QuotientGroup.mk'_surjective _).comp fs) (le_comap_map _ _))
    have less : Nat.card (G ⧸ R) < Nat.card G := by
      rw [← R.card_mul_index]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero FiniteIndex.index_ne_zero)
        (R.one_lt_card_iff_ne_bot.mpr rn)
    exact lift_conj (ih _ less (N.map f) (hn.image f fs) ⟨_,hK.image f fs⟩ rfl)
      hj hK (same.ge.trans inf_le_left) inf_le_left
  · have : Group.IsSolvable (L ⧸ N.subgroupOf L) :=
      Group.isSolvable_of_isSolvable_injective
        ((QuotientGroup.map_injective_iff (N.subgroupOf L) N L.subtype le_rfl).mpr le_rfl)
    have small := card_lt_of_lt (lt_top_iff_ne_top.mpr whole)
    rw [card_top] at small
    have hn' : IsHall πᶜ (N.subgroupOf L) := by
      refine ⟨fun r hr d => hn.1 r hr (d.trans
        (card_comap_dvd_of_injective N L.subtype L.subtype_injective)), ?_⟩
      exact fun r hr d => hn.2 r hr (d.trans (relIndex_dvd_index_of_normal _ _))
    exact conj_of_good_subgroup (ih _ small (N.subgroupOf L) hn'
      ⟨_, IsHall.subgroupOf hK kl⟩ rfl) hj hK jl kl

theorem certificate {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hc : (Nat.card N).Coprime N.index)
    (hs : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
    (H K : Subgroup G) (hH : N.IsComplement' H) (hK : N.IsComplement' K) :
    ∃ n : N, H.map (MulAut.conj n.val).toMonoidHom = K := by
  have aux : ∃ g : G, conj g H = K := by
    rcases hs with hn | hq
    · exact SolvableKernel.kernel N hc H K hH hK
    let π : Set ℕ := {p | p ∣ N.index}
    have hn : IsHall πᶜ N :=
      ⟨fun _ hp hd he => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd he hc,
        fun _ _ hd h => h hd⟩
    have comp (U : Subgroup G) (hu : N.IsComplement' U) : IsHall π U := by
      refine ⟨fun p _ d => ?_, fun p hp d e => ?_⟩
      · change p ∣ N.index
        rwa [hu.symm.index_eq_card]
      · rw [hu.index_eq_card] at d
        exact hn.1 p hp d e
    exact (quotientCase π N hn ⟨H, comp H hH⟩).2 H K (comp H hH) (comp K hK)
  obtain ⟨g, hg⟩ := aux
  obtain ⟨⟨n,h⟩, rfl, -⟩ := IsComplement.existsUnique hH g
  have fixed : conj (h : G) H = H := mem_normalizer_iff_map_conj_eq.mp (H.le_normalizer h.2)
  exact ⟨n, by simpa only [← conj_conj, fixed] using hg⟩

end Arche.Lessons.Astra.SolvableSchurZassenhaus1.Conjugacy

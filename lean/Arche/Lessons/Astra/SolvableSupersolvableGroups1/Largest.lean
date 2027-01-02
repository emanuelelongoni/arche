import Mathlib
import Arche.Lessons.Solvable.SupersolvableChiefFactors
import Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Find
import Arche.Lessons.Nilpotent.DirectProductOfSylows

namespace Arche.Lessons.Astra.SolvableSupersolvableGroups1.Largest
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.Solvable.SupersolvableChiefFactors Arche.Lessons.Solvable.SupersolvableClosure
open Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Find
open Arche.Lessons.Nilpotent.DirectProductOfSylows
open Subgroup QuotientGroup

universe u
variable {G : Type u} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

private lemma finish (P : Sylow p G) (H : Subgroup G) [H.Normal]
    (h : IsPGroup p H) (i : ¬ p ∣ H.index) : P.Normal := by
  have := Sylow.unique_of_normal (h.toSylow i) (inferInstanceAs H.Normal)
  exact P.normal_of_subsingleton

private lemma mixed (N : Subgroup G) [N.Normal] (hr : (Nat.card N).Prime)
    (lt : Nat.card N < p) {a : ℕ} (card : Nat.card G = Nat.card N * p^a)
    (S : Sylow p G) : S.Normal := by
  obtain ⟨b,hb⟩ := S.isPGroup.exists_card_eq
  have co : Nat.Coprime (Nat.card S) (Nat.card N) := by
    rw [hb]
    exact (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr.pos lt)).pow_left b
  have hc : Nat.card S = p^a := by
    apply Nat.dvd_antisymm
    · apply co.dvd_of_dvd_mul_left
      rw [← card]
      exact card_subgroup_dvd_card _
    · exact S.pow_dvd_card_of_pow_dvd_card (card ▸ dvd_mul_left _ _)
  have full : (S : Subgroup G) ⊔ N = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [card_sup_of_inf_eq_bot (inf_eq_bot_of_coprime_card co),hc,card,mul_comm]
  have : Fact (Nat.card N).Prime := ⟨hr⟩
  have : IsCyclic N := isCyclic_of_prime_card rfl
  let f : S →* MulAut N := (MulAut.conjNormal : G →* MulAut N).comp S.toSubgroup.subtype
  have cop : Nat.Coprime (Nat.card S) (Nat.card (MulAut N)) := by
    rw [hc,IsCyclic.card_mulAut,Nat.totient_prime hr]
    exact (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (by have := hr.one_lt; omega) (by omega))).pow_left a
  have trivial : f.range = ⊥ := by
    apply Subgroup.card_eq_one.mp
    exact Nat.eq_one_of_dvd_coprimes cop (Subgroup.card_range_dvd f)
      f.range.card_subgroup_dvd_card
  have comm : N ≤ centralizer (S : Set G) := by
    intro n hn s hs
    have he : f ⟨s,hs⟩ = 1 := Subgroup.mem_bot.mp
      (trivial ▸ (show f ⟨s,hs⟩ ∈ f.range from ⟨_,rfl⟩))
    exact mul_inv_eq_iff_eq_mul.mp (congrArg (fun α : MulAut N => (α ⟨n,hn⟩ : G)) he)
  apply normalizer_eq_top_iff.mp
  apply top_le_iff.mp
  rw [← full]
  exact sup_le le_normalizer (comm.trans (centralizer_le_normalizer _))

theorem normal (D : Type u) [Group D] [Finite D] (hs : IsSupersolvable D)
    (p : ℕ) [hp : Fact p.Prime] (dp : p ∣ Nat.card D)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ Nat.card D → q ≤ p) (P : Sylow p D) : P.Normal := by
  induction e : Nat.card D using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    subst n
    have : Nontrivial D := Finite.one_lt_card_iff_nontrivial.mp
      (hp.out.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos dp))
    obtain ⟨N,m⟩ := exists_minimal (G := D)
    have := m.1
    have hr := (chief_factors_by_projection D).2 hs N m
    have smaller : Nat.card (D ⧸ N) < Nat.card D := by
      rw [N.card_eq_card_quotient_mul_card_subgroup]
      exact lt_mul_of_one_lt_right Nat.card_pos hr.one_lt
    by_cases d : p ∣ N.index
    · let Q : Sylow p (D ⧸ N) := default
      have hQ : Q.Normal := ih _ smaller (D ⧸ N)
        (isSupersolvable_of_surjective hs _ (mk'_surjective N))
        d (fun q hq dq => hmax q hq (dvd_trans dq N.index_dvd_card)) Q rfl
      let T := (Q : Subgroup (D ⧸ N)).comap (mk' N)
      have : T.Normal := hQ.comap _
      have idx : ¬ p ∣ T.index := by
        rw [show T.index = Q.index from Q.toSubgroup.index_comap_of_surjective (mk'_surjective N)]
        exact Q.not_dvd_index
      obtain ⟨a,ha⟩ := Q.isPGroup.exists_card_eq
      have card : Nat.card T = Nat.card N * p^a := by
        rw [← ha,← Nat.card_prod]
        exact Nat.card_congr (preimageMkEquivSubgroupProdSet N (Q : Set (D ⧸ N)))
      rcases (hmax _ hr N.card_subgroup_dvd_card).eq_or_lt with eq|lt
      · rw [eq,mul_comm,← pow_succ] at card
        exact finish P T (IsPGroup.of_card card) idx
      · have le : N ≤ T := by
          intro x hx
          change mk' N x ∈ Q
          rw [mk'_apply,(eq_one_iff x).mpr hx]
          exact Q.one_mem
        have e := Nat.card_congr (subgroupOfEquivOfLe le).toEquiv
        let S : Sylow p T := default
        have sn : S.Normal := mixed (N.subgroupOf T) (by rwa [e]) (by rwa [e])
          (a := a) (by rwa [e]) S
        have : S.Characteristic := S.characteristic_of_normal sn
        apply finish P (S.toSubgroup.map T.subtype) (S.isPGroup.map T.subtype)
        rw [index_map_subtype]
        exact hp.out.not_dvd_mul S.not_dvd_index idx
    · rw [← N.card_mul_index] at dp
      have he := (Nat.prime_dvd_prime_iff_eq hp.out hr).mp ((hp.out.dvd_mul.mp dp).resolve_right d)
      exact finish P N (IsPGroup.of_card (show Nat.card N = p^1 by rw [pow_one,he])) d

end Arche.Lessons.Astra.SolvableSupersolvableGroups1.Largest

import Arche.Lessons.Astra.SolvableSupersolvableGroups1.Largest
import Mathlib
import Arche.Lessons.Solvable.SupersolvableChiefFactors
import Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Find
import Arche.Lessons.Astra.SolvableSchurZassenhaus1.Transversals
import Arche.Lessons.Nilpotent.DirectProductOfSylows

namespace Arche.Lessons.Astra.SolvableSupersolvableGroups1.Orders
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.Tools
open Arche.Lessons.Solvable.SupersolvableChiefFactors Arche.Lessons.Solvable.SupersolvableClosure
open Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Find
open Arche.Lessons.Astra.SolvableSchurZassenhaus1
open Arche.Lessons.Nilpotent.DirectProductOfSylows
open Subgroup QuotientGroup

universe u
variable {G : Type u} [Group G] [Finite G]

private lemma liftOrder (N : Subgroup G) [N.Normal] {e : ℕ}
    (H : Subgroup (G ⧸ N)) (h : Nat.card H = e) :
    ∃ K : Subgroup G, N ≤ K ∧ Nat.card K = Nat.card N * e ∧
      Nat.card (N.subgroupOf K) = Nat.card N ∧ (N.subgroupOf K).index = e := by
  let K := H.comap (mk' N)
  have le : N ≤ K := by
    intro x hx
    change mk' N x ∈ H
    rw [mk'_apply,(eq_one_iff x).mpr hx]
    exact H.one_mem
  have card : Nat.card K = Nat.card N * e := by
    rw [← h,← Nat.card_prod]
    exact Nat.card_congr (preimageMkEquivSubgroupProdSet N H)
  have hc := Nat.card_congr (subgroupOfEquivOfLe le).toEquiv
  refine ⟨K,le,card,hc,?_⟩
  have r := (N.subgroupOf K).card_mul_index
  rw [hc,card] at r
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos r

private lemma smaller (N : Subgroup G) [N.Normal] (ne : N ≠ ⊥) :
    Nat.card (G ⧸ N) < Nat.card G := by
  rw [N.card_eq_card_quotient_mul_card_subgroup]
  exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr ne)

theorem peel (G : Type u) [Group G] [Finite G] (h : IsSupersolvable G)
    (d : ℕ) (hd : d ∣ Nat.card G) : ∃ H : Subgroup G, Nat.card H = d := by
  induction e : Nat.card G using Nat.strong_induction_on generalizing G d with
  | _ n ih =>
    subst n
    rcases subsingleton_or_nontrivial G with h0 | h0
    · rw [Nat.card_eq_one_iff_unique.mpr ⟨h0,inferInstance⟩,Nat.dvd_one] at hd
      exact ⟨⊥,by rw [card_bot,hd]⟩
    obtain ⟨N,m⟩ := exists_minimal (G := G)
    have := m.1
    have hp := (chief_factors_by_projection G).2 h N m
    have ih' := ih _ (smaller N m.2.1) (G ⧸ N)
      (isSupersolvable_of_surjective h _ (mk'_surjective N))
    rw [← N.card_mul_index] at hd
    by_cases div : Nat.card N ∣ d
    · obtain ⟨a,rfl⟩ := div
      have ha : a ∣ Nat.card (G ⧸ N) := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
      obtain ⟨H,hH⟩ := ih' a ha rfl
      obtain ⟨K,_,hK,_⟩ := liftOrder N H hH
      exact ⟨K,hK⟩
    · have co := hp.coprime_iff_not_dvd.mpr div
      obtain ⟨H,hH⟩ := ih' d (co.symm.dvd_of_dvd_mul_left hd) rfl
      obtain ⟨K,_,hK,card,idx⟩ := liftOrder N H hH
      have : Fact (Nat.card N).Prime := ⟨hp⟩
      have : IsCyclic (N.subgroupOf K) := isCyclic_of_prime_card card
      have : IsMulCommutative (N.subgroupOf K) := IsCyclic.isMulCommutative
      obtain ⟨L,hL⟩ := (Transversals.certificate (N.subgroupOf K) (by rwa [card,idx])).1
      have hc := hL.card_mul_card
      rw [card,hK] at hc
      exact ⟨L.map K.subtype, (card_map_of_injective K.subtype_injective).trans
        (Nat.eq_of_mul_eq_mul_left hp.pos hc)⟩

/-- Follow a chief series down from a normal p-subgroup. Each step divides the order by p. -/
private lemma piece (h : IsSupersolvable G) {p a b : ℕ} (hp : p.Prime)
    (P : Subgroup G) [P.Normal] (hc : Nat.card P = p^a) (hb : b ≤ a) :
    ∃ Q : Subgroup G, Q.Normal ∧ Q ≤ P ∧ Nat.card Q = p^b := by
  obtain ⟨S,hs,i,hi⟩ := exists_chief_through P
  have sn := isNormal_iff.mp hs.1
  suffices aux : ∀ (j t : ℕ), Nat.card (tm S j) = p^t → b ≤ t →
      ∃ Q : Subgroup G, Q.Normal ∧ Q ≤ tm S j ∧ Nat.card Q = p^b by
    rw [← hi]
    exact aux i a (hi.symm ▸ hc) hb
  intro j t
  induction t generalizing j with
  | zero =>
    intro card le
    exact ⟨_, sn j,le_rfl,(show b = 0 by omega).symm ▸ card⟩
  | succ t ih =>
    intro card le
    rcases eq_or_lt_of_le le with he|lt
    · exact ⟨_,sn j,le_rfl,he.symm ▸ card⟩
    have hj : j < S.length := by
      by_contra! hge
      rw [tm_of_le S hge,card_bot] at card
      exact hp.not_dvd_one (card.symm ▸ dvd_pow_self p (Nat.succ_ne_zero t))
    have := sn (j+1)
    have prime := primeFactor_iff.mp (prime_of_isChiefFactor h ((isChief_iff.mp hs).2 j hj))
    have down := tm_antitone S j.le_succ
    have eq := relIndex_mul_relIndex ⊥ _ _ bot_le down
    rw [relIndex_bot_left,relIndex_bot_left,card] at eq
    have e := (Nat.prime_dvd_prime_iff_eq prime hp).mp
      (prime.dvd_of_dvd_pow (eq ▸ dvd_mul_left _ _))
    rw [e,pow_succ] at eq
    obtain ⟨Q,n,q,c⟩ := ih (j+1) (Nat.eq_of_mul_eq_mul_right hp.pos eq) (by omega)
    exact ⟨Q,n,q.trans down,c⟩

theorem byTower
    (G : Type u) [Group G] [Finite G] (h : IsSupersolvable G)
    (d : ℕ) (hd : d ∣ Nat.card G) : ∃ H : Subgroup G, Nat.card H = d := by
  induction eq : Nat.card G using Nat.strong_induction_on generalizing G d with
  | _ n ih =>
    subst n
    by_cases ht : Nat.card G = 1
    · rw [ht,Nat.dvd_one] at hd
      exact ⟨⊥,by rw [card_bot,hd]⟩
    obtain ⟨r,hr,dr⟩ := Nat.exists_prime_and_dvd ht
    let M := (Nat.card G).primeFactors
    have hM : M.Nonempty := ⟨r,Nat.mem_primeFactors.mpr ⟨hr,dr,Nat.card_pos.ne'⟩⟩
    let p := M.max' hM
    obtain ⟨hp,dp,_⟩ := Nat.mem_primeFactors.mp (M.max'_mem hM)
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p G := default
    have normal : P.Normal := Largest.normal G h p dp (fun q hq dq =>
      M.le_max' q (Nat.mem_primeFactors.mpr ⟨hq,dq,Nat.card_pos.ne'⟩)) P
    let N := (P : Subgroup G)
    obtain ⟨a,ha⟩ := P.isPGroup.exists_card_eq
    have split := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (x := d)
      P.card_coprime_index).mpr (N.card_mul_index.symm ▸ hd)
    obtain ⟨b,hb,part⟩ := (Nat.dvd_prime_pow hp).mp
      ((Nat.gcd_dvd_right d (Nat.card N)).trans ha.dvd)
    let e := Nat.gcd d N.index
    have de : e ∣ Nat.card (G ⧸ N) := Nat.gcd_dvd_right _ _
    have cop : Nat.Coprime (Nat.card N) e :=
      P.card_coprime_index.coprime_dvd_right (Nat.gcd_dvd_right _ _)
    have prod : p^b * e = d := by rw [← part]; exact split
    obtain ⟨H,hH⟩ := ih _ (smaller N (P.ne_bot_of_dvd_card dp)) (G ⧸ N)
      (isSupersolvable_of_surjective h _ (mk'_surjective N)) e de rfl
    obtain ⟨K,_,hK,card,idx⟩ := liftOrder N H hH
    obtain ⟨L,hL⟩ := exists_right_complement'_of_coprime (N := N.subgroupOf K)
      (by rwa [card,idx])
    have cl : Nat.card L = e := by
      have ce := hL.card_mul_card
      rw [card,hK] at ce
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos ce
    obtain ⟨Q,n,q,c⟩ := piece (isSupersolvable_subgroup h K) hp (N.subgroupOf K)
      (card.trans ha) hb
    have co : Nat.Coprime (Nat.card L) (Nat.card Q) := by
      rw [cl]
      exact cop.symm.coprime_dvd_right ((card_dvd_of_le q).trans card.dvd)
    refine ⟨(L ⊔ Q).map K.subtype,?_⟩
    rw [card_map_of_injective K.subtype_injective,
      card_sup_of_inf_eq_bot (inf_eq_bot_of_coprime_card co),cl,c,mul_comm,prod]

end Arche.Lessons.Astra.SolvableSupersolvableGroups1.Orders

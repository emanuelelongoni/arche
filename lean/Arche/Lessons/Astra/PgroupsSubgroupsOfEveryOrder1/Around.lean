import Arche.Lessons.PGroups.CentralChain
import Arche.Lessons.PGroups.PCentre

namespace Arche.Lessons.Astra.PgroupsSubgroupsOfEveryOrder1.Around
open Subgroup Arche.Lessons.PGroups

variable {G : Type*} [Group G] [Finite G] {p n k : ℕ} [hp : Fact p.Prime]

private lemma liftCard (Z : Subgroup G) [Z.Normal] (B : Subgroup (G ⧸ Z)) :
    Nat.card (B.comap (QuotientGroup.mk' Z)) = Nat.card B * Nat.card Z := by
  have e := (B.comap (QuotientGroup.mk' Z)).card_mul_index
  rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective Z),
    Z.card_eq_card_quotient_mul_card_subgroup, ← B.card_mul_index, mul_right_comm _ B.index] at e
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero index_ne_zero_of_finite) e

private lemma imageCard {Z N : Subgroup G} [Z.Normal] (h : Z ≤ N) :
    Nat.card (N.map (QuotientGroup.mk' Z)) * Nat.card Z = Nat.card N := by
  rw [← liftCard, comap_map_eq_self (by rw [QuotientGroup.ker_mk']; exact h)]

private lemma centralSub (hg : Nat.card G = p^n) (N : Subgroup G) [N.Normal] (hn : N ≠ ⊥) :
    ∃ Z : Subgroup G, Z.Normal ∧ Z ≤ N ∧ Nat.card Z = p := by
  let A := N ⊓ center G
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp
    (hp.out.one_lt.trans_le (PCentre.normalFixed hg N hn).2.1)
  obtain ⟨a,ha⟩ := (nontrivial_iff_exists_ne (1 : A)).mp this
  obtain ⟨r,hr⟩ := IsPGroup.iff_orderOf.mp ((IsPGroup.of_card hg).to_subgroup A) a
  cases r with
  | zero => exact (ha (orderOf_eq_one_iff.mp (by simpa using hr))).elim
  | succ r =>
    let z : G := (a ^ p^r : A)
    have h : zpowers z ≤ A := zpowers_le.mpr (a ^ p^r : A).property
    refine ⟨_,normal_of_le_center (h.trans inf_le_right),h.trans inf_le_left,?_⟩
    rw [Nat.card_zpowers]
    unfold z
    rw [orderOf_coe, orderOf_pow_of_dvd (pow_ne_zero _ hp.out.ne_zero)
      (by rw [hr]; exact pow_dvd_pow p (Nat.le_succ r)), hr,
      Nat.pow_div (Nat.le_succ r) hp.out.pos, show r+1-r=1 by omega, pow_one]

private lemma below (hg : Nat.card G = p^n) (N : Subgroup G) [hn : N.Normal]
    (hc : Nat.card N = p^k) (j : ℕ) (hj : j ≤ k) :
    ∃ M : Subgroup G, M.Normal ∧ M ≤ N ∧ Nat.card M = p^j := by
  induction n generalizing G k j
  all_goals
    rcases j with _|j
    · exact ⟨⊥,inferInstance,bot_le,by rw [pow_zero,card_bot]⟩
    rcases k with _|k
    · omega
    have ne : N ≠ ⊥ := fun e => (Nat.one_lt_pow (Nat.succ_ne_zero k) hp.out.one_lt).ne
      (hc.symm.trans (card_eq_one.mpr e)).symm
  · have h := N.card_subgroup_dvd_card
    rw [hg,pow_zero] at h
    exact (ne (card_eq_one.mp (Nat.dvd_one.mp h))).elim
  case succ.succ.succ n ih _ _ =>
      obtain ⟨Z,hz,le,hpZ⟩ := centralSub hg N ne
      let f := QuotientGroup.mk' Z
      have q : Nat.card (G ⧸ Z) = p^n := by
        have e := Z.card_eq_card_quotient_mul_card_subgroup
        rw [hg,pow_succ,hpZ] at e
        exact Nat.eq_of_mul_eq_mul_right hp.out.pos e.symm
      have c := imageCard le
      rw [hpZ,hc,pow_succ] at c
      have : (N.map f).Normal := hn.map f (QuotientGroup.mk'_surjective _)
      obtain ⟨B,hb,hsub,hbcard⟩ := ih q (N.map f)
        (Nat.eq_of_mul_eq_mul_right hp.out.pos c) j (by omega)
      refine ⟨B.comap f,hb.comap f,(comap_mono hsub).trans ?_,?_⟩
      · exact (comap_map_eq_self (by unfold f; rw [QuotientGroup.ker_mk']; exact le)).le
      · rw [liftCard,hbcard,hpZ,pow_succ]


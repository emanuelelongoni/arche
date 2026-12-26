import Arche.Lessons.PGroups.PCentre
import Arche.Lessons.PGroups.AbelianSubgroupsOfEveryOrder

namespace Arche.Lessons.Astra.PgroupsSubgroupsOfEveryOrder1.Orders

open Subgroup Arche.Lessons.PGroups

variable {G : Type*} [Group G] {p n : ℕ}

private theorem centralNormal {H : Subgroup G} (h : H ≤ center G) : H.Normal :=
  ⟨fun x hx g => by rwa [mem_center_iff.1 (h hx) g, mul_inv_cancel_right]⟩

private theorem liftNormal [Finite G] (Z : Subgroup G) [Z.Normal]
    (M : Subgroup (G ⧸ Z)) (hm : M.Normal) :
    ∃ N : Subgroup G, N.Normal ∧ Z ≤ N ∧ Nat.card N = Nat.card M * Nat.card Z := by
  refine ⟨M.comap (QuotientGroup.mk' Z), hm.comap _, ?_, ?_⟩
  · conv_lhs => rw [← QuotientGroup.ker_mk' Z]
    exact ker_le_comap _ _
  · have e := (M.comap (QuotientGroup.mk' Z)).card_mul_index
    rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)] at e
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := M)))
    rw [e, mul_right_comm, M.card_mul_index]
    exact card_eq_card_quotient_mul_card_subgroup Z

private theorem byElement (hp : p.Prime) (hg : Nat.card G = p ^ n) (k : ℕ) (hk : k ≤ n) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ^ k := by
  induction n generalizing G k with
  | zero => exact ⟨⊤, inferInstance, by rw [card_top, hg, Nat.le_zero.1 hk]⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨⊥, inferInstance, by rw [card_bot, pow_zero]⟩
    | succ k =>
      have : Fact p.Prime := ⟨hp⟩
      have : Finite G := Nat.finite_of_card_ne_zero (hg ▸ pow_ne_zero _ hp.ne_zero)
      have : Nontrivial (center G) := Finite.one_lt_card_iff_nontrivial.1
        (hp.one_lt.trans_le (PCentre.centreFixed hg (Nat.succ_pos _)).2.1)
      obtain ⟨x, hx⟩ := exists_ne (1 : center G)
      obtain ⟨t, ht⟩ := IsPGroup.iff_orderOf.1 ((IsPGroup.of_card hg).to_subgroup (center G)) x
      cases t with
      | zero => exact (hx (orderOf_eq_one_iff.1 (by simpa using ht))).elim
      | succ t =>
        let z : G := (x ^ p ^ t : center G)
        have hz : orderOf z = p := by
          rw [orderOf_coe, orderOf_pow_of_dvd (pow_ne_zero t hp.ne_zero)
            (ht ▸ pow_dvd_pow p t.le_succ), ht, pow_succ,
            Nat.mul_div_cancel_left _ (pow_pos hp.pos t)]
        have : (zpowers z).Normal := centralNormal (zpowers_le.2 (x ^ p ^ t).2)
        have hc : Nat.card (zpowers z) = p := by rw [Nat.card_zpowers, hz]
        have hq : Nat.card (G ⧸ zpowers z) = p ^ n := by
          have e := card_eq_card_quotient_mul_card_subgroup (zpowers z)
          rw [hg, hc, pow_succ] at e
          exact (Nat.eq_of_mul_eq_mul_right hp.pos e).symm
        obtain ⟨M, hm, em⟩ := ih hq k (by omega)
        obtain ⟨N, hn, -, en⟩ := liftNormal _ M hm
        exact ⟨N, hn, by rw [en, em, hc, pow_succ]⟩

theorem quotientByCentralElement (hp : p.Prime) (hg : Nat.card G = p ^ n) :
    (∀ k ≤ n, ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ^ k) ∧
    (∀ d ∣ Nat.card G, ∃ N : Subgroup G, N.Normal ∧ Nat.card N = d) := by
  refine ⟨byElement hp hg, fun d hd => ?_⟩
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).1 (hg ▸ hd : d ∣ p ^ n)
  exact byElement hp hg k hk

#check Subgroup.eq_of_le_of_card_ge
#check Subgroup.card_subgroup_dvd_card
#check Subgroup.card_dvd_of_le
#check Subgroup.card_map_of_injective

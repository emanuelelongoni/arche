import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-! # An abelian group of prime power order has a subgroup of every possible order -/

namespace Arche.Lessons.PGroups.AbelianSubgroupsOfEveryOrder

open Subgroup

/-- `grp.pgroups.abelian-subgroups-of-every-order.proof-quotient-by-an-element-of-order-p`. -/
theorem quotient_by_an_element_of_order_p {p : ℕ} (hp : p.Prime) {A : Type*} [CommGroup A] {a : ℕ}
    (hA : Nat.card A = p ^ a) (m : ℕ) (hm : m ≤ a) : ∃ M : Subgroup A, Nat.card M = p ^ m := by
  induction a generalizing A m with
  | zero => exact ⟨⊥, by rw [Nat.le_zero.1 hm, card_bot, pow_zero]⟩
  | succ a ih =>
    rcases m with _ | m
    · exact ⟨⊥, by rw [card_bot, pow_zero]⟩
    -- An element `x ≠ 1` has the order `p ^ t` with `t ≥ 1`; `y = x ^ p ^ (t-1)` has order `p`.
    have : Finite A := Nat.finite_of_card_ne_zero (hA ▸ pow_ne_zero _ hp.ne_zero)
    have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.1
      (hA ▸ Nat.one_lt_pow (Nat.succ_ne_zero a) hp.one_lt)
    obtain ⟨x, hx⟩ := exists_ne (1 : A)
    obtain ⟨t, -, ht⟩ := (Nat.dvd_prime_pow hp).1 (hA ▸ orderOf_dvd_natCard x)
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := Nat.exists_eq_succ_of_ne_zero fun h => hx (by
      rwa [h, pow_zero, orderOf_eq_one_iff] at ht)
    let y := x ^ p ^ t
    have hy : orderOf y = p := by
      rw [orderOf_pow_of_dvd (pow_ne_zero t hp.ne_zero) (ht ▸ pow_dvd_pow p t.le_succ), ht,
        pow_succ, Nat.mul_div_cancel_left _ (pow_pos hp.pos t)]
    have cY : Nat.card (zpowers y) = p := by rw [Nat.card_zpowers, hy]
    have cQ : Nat.card (A ⧸ zpowers y) = p ^ a := by
      have := card_eq_card_quotient_mul_card_subgroup (zpowers y)
      rw [hA, cY, pow_succ] at this
      exact (Nat.eq_of_mul_eq_mul_right hp.pos this).symm
    obtain ⟨M', hM'⟩ := ih cQ m (Nat.succ_le_succ_iff.1 hm)
    -- The preimage of the subgroup found in the quotient.
    refine ⟨M'.comap (QuotientGroup.mk' (zpowers y)), ?_⟩
    have h1 := (M'.comap (QuotientGroup.mk' (zpowers y))).card_mul_index
    have h2 := M'.card_mul_index
    rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective _), hA] at h1
    rw [hM', cQ] at h2
    refine Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (index_ne_zero_of_finite (H := M'))) ?_
    rw [h1, pow_succ p m, mul_right_comm, h2, pow_succ]

end Arche.Lessons.PGroups.AbelianSubgroupsOfEveryOrder

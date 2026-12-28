import Mathlib

namespace Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Induction
open Subgroup Group
variable {G : Type*} [Group G] {p n : ℕ}

private theorem descend (hp : p.Prime) (h : Nat.card G = p ^ n) :
    IsNilpotent G ∧ nilpotencyClass G ≤ n := by
  let : Fact p.Prime := ⟨hp⟩
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    have : Finite G := Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero n hp.ne_zero)
    by_cases z : n = 0
    · rw [z,pow_zero] at h
      have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
      exact ⟨inferInstance,(nilpotencyClass_zero_iff_subsingleton.mpr this).trans_le
        (Nat.zero_le _)⟩
    have pg := IsPGroup.of_card h
    have : Nontrivial G := pg.nontrivial_iff_card.mpr ⟨n,Nat.pos_of_ne_zero z,h⟩
    have hc := (one_lt_card_iff_ne_bot _).mpr pg.bot_lt_center.ne'
    obtain ⟨m,hm⟩ := (pg.to_quotient (center G)).exists_card_eq
    have lt : m < n := by
      rw [← pow_lt_pow_iff_right₀ hp.one_lt, ← hm, ← h,
        card_eq_card_quotient_mul_card_subgroup (center G)]
      exact lt_mul_of_one_lt_right Nat.card_pos hc
    obtain ⟨hn,le⟩ := ih m lt hm
    have : IsNilpotent G := of_quotient_center_nilpotent hn
    exact ⟨this,by rw [nilpotencyClass_eq_quotient_center_add_one]; omega⟩

theorem throughCentre (hp : p.Prime) (h : Nat.card G = p ^ n) :
    IsNilpotent G ∧ nilpotencyClass G ≤ n ∧
    (∀ i, upperCentralSeries G i ≠ ⊤ →
      upperCentralSeries G i < upperCentralSeries G (i+1)) ∧
    ∀ i ≤ nilpotencyClass G, p^i ≤ Nat.card (upperCentralSeries G i) := by
  obtain ⟨hn,le⟩ := descend hp h
  let : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero n hp.ne_zero)
  have pg := IsPGroup.of_card h
  let Z := upperCentralSeries G
  have step (i : ℕ) (hi : Z i ≠ ⊤) : Z i < Z (i+1) :=
    (upperCentralSeries_mono G (Nat.le_succ i)).lt_of_ne fun eq =>
      hi (upperCentralSeries.eq_top (Nat.ne_of_lt (Nat.lt_succ_self i)) eq)
  refine ⟨hn,le,step,?_⟩
  intro i hi
  induction i with
  | zero => rw [pow_zero]; exact Nat.card_pos
  | succ i ih =>
    have proper : Z i ≠ ⊤ := fun e =>
      (Nat.not_succ_le_self i) (hi.trans (upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp e))
    have lt := (ih ((Nat.le_succ i).trans hi)).trans_lt (card_lt_of_lt (step i proper))
    obtain ⟨k,hk⟩ := (pg.to_subgroup (Z (i+1))).exists_card_eq
    change p^(i+1) ≤ Nat.card (Z (i+1))
    rw [hk] at lt ⊢
    exact pow_le_pow_right₀ hp.one_lt.le ((pow_lt_pow_iff_right₀ hp.one_lt).mp lt)

end Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Induction

import Mathlib

namespace Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Upper
open Subgroup Group
variable {G : Type*} [Group G] {p n : ℕ}

theorem cannotStall (hp : p.Prime) (h : Nat.card G = p ^ n) :
    IsNilpotent G ∧ nilpotencyClass G ≤ n ∧
    (∀ i, upperCentralSeries G i ≠ ⊤ →
      upperCentralSeries G i < upperCentralSeries G (i+1)) ∧
    ∀ i ≤ nilpotencyClass G, p^i ≤ Nat.card (upperCentralSeries G i) := by
  let : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (h ▸ pow_ne_zero n hp.ne_zero)
  have pg := IsPGroup.of_card h
  let Z := upperCentralSeries G
  have step (i : ℕ) (hi : Z i ≠ ⊤) : Z i < Z (i+1) := by
    have : Nontrivial (G ⧸ Z i) := (QuotientGroup.nontrivial_iff).mpr hi
    have c := (pg.to_quotient (Z i)).bot_lt_center
    obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_lt c
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Z i) y
    refine lt_of_le_not_ge (upperCentralSeries_mono G (Nat.le_succ i)) ?_
    intro le
    apply hn
    apply (QuotientGroup.eq_one_iff x).mpr
    apply le
    change x ∈ upperCentralSeriesStep (Z i)
    rw [upperCentralSeriesStep_eq_comap_center]
    exact hy
  have bound (i : ℕ) (hi : ∀ j < i, Z j ≠ ⊤) : p^i ≤ Nat.card (Z i) := by
    induction i with
    | zero => rw [pow_zero]; exact Nat.card_pos
    | succ i ih =>
      have lt := card_lt_of_lt (step i (hi i (Nat.lt_succ_self i)))
      obtain ⟨k,hk⟩ := (pg.to_subgroup (Z (i+1))).exists_card_eq
      rw [hk] at lt ⊢
      have a := (ih fun j hj => hi j (by omega)).trans_lt lt
      exact pow_le_pow_right₀ hp.one_lt.le ((pow_lt_pow_iff_right₀ hp.one_lt).mp a)
  have top : Z n = ⊤ := by
    by_contra ht
    have a := bound (n+1) fun j hj he => ht (top_unique
      (he ▸ (show Z j ≤ Z n from upperCentralSeries_mono G (by omega))))
    have b := a.trans (Nat.le_of_dvd Nat.card_pos (Z (n+1)).card_subgroup_dvd_card)
    rw [h] at b
    exact (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self n)).not_ge b
  have : IsNilpotent G := ⟨n,top⟩
  refine ⟨inferInstance,upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp top,step,?_⟩
  intro i hi
  exact bound i fun j hj e => (hj.trans_le hi).not_ge
    (upperCentralSeries_eq_top_iff_nilpotencyClass_le.mp e)

end Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Upper

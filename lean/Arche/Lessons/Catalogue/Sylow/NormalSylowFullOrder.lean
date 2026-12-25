import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-! A normal Sylow subgroup, that is a maximal `p`-subgroup which is normal, has index prime to `p`
and so the full order `p ^ n`. Two proofs in the quotient group. -/

set_option autoImplicit false

namespace Arche.Lessons.Catalogue.Sylow.NormalSylowFullOrder

open Subgroup

universe u
variable {G : Type u} [Group G] [Finite G]

omit [Finite G] in
/-- The step from the first conclusion to the second, as in the statement: compare the powers of
`p` in `p ^ n * m = p ^ k * [G : N]`. -/
theorem order_of_index {p n m : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m)
    (N : Subgroup G) (hN : ∃ k, Nat.card N = p ^ k) (hi : ¬ p ∣ N.index) :
    Nat.card N = p ^ n := by
  obtain ⟨k, hk⟩ := hN
  have h : p ^ k * N.index = p ^ n * m := by rw [← hk, N.card_mul_index, hG]
  have le1 : k ≤ n := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1
    ((((Nat.Prime.coprime_iff_not_dvd hp).2 hm).pow_left k).dvd_of_dvd_mul_right ⟨_, h.symm⟩)
  have le2 : n ≤ k := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1
    ((((Nat.Prime.coprime_iff_not_dvd hp).2 hi).pow_left n).dvd_of_dvd_mul_right ⟨_, h⟩)
  rw [hk, le_antisymm le1 le2]

/-- Atom: `grp.sylow.normal-sylow-index.proof-cauchy-in-the-quotient`. The preimage of a subgroup
of order `p` of `G / N` is a `p`-subgroup larger than `N`. -/
theorem by_a_subgroup_of_the_quotient {p n m : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ n * m)
    (hm : ¬ p ∣ m) (N : Sylow p G) (hN : (N : Subgroup G).Normal) :
    ¬ p ∣ (N : Subgroup G).index ∧ Nat.card (N : Subgroup G) = p ^ n := by
  have := Fact.mk hp
  have first : ¬ p ∣ (N : Subgroup G).index := by
    intro h
    -- Cauchy's theorem in the quotient
    rw [index_eq_card] at h
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ (N : Subgroup G)) p h
    let Hbar : Subgroup (G ⧸ (N : Subgroup G)) := zpowers x
    have cbar : Nat.card Hbar = p := (Nat.card_zpowers x).trans hx
    -- the subgroup H of G with H / N = Hbar
    let π := QuotientGroup.mk' (N : Subgroup G)
    let H : Subgroup G := Hbar.comap π
    have le : (N : Subgroup G) ≤ H := by
      intro g hg
      change π g ∈ Hbar
      rw [show π g = 1 from (QuotientGroup.eq_one_iff g).2 hg]
      exact Hbar.one_mem
    -- its order is p |N|
    have card : Nat.card H = p * Nat.card (N : Subgroup G) := by
      have i : H.index = Hbar.index :=
        index_comap_of_surjective Hbar (QuotientGroup.mk'_surjective _)
      have e1 := H.card_mul_index
      have e2 := (N : Subgroup G).card_mul_index
      have e3 := Hbar.card_mul_index
      rw [← index_eq_card, cbar] at e3
      have pos : 0 < Hbar.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
      apply Nat.eq_of_mul_eq_mul_right pos
      rw [← i, e1, ← e2, ← e3, i]
      ring
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp N.isPGroup
    have pH : IsPGroup p H := IsPGroup.iff_card.mpr
      ⟨k + 1, by rw [card, show Nat.card (N : Subgroup G) = p ^ k from hk]; ring⟩
    -- against maximality
    have same : H = N := N.maximal_isPGroup.eq_of_ge pH le
    rw [same] at card
    have pos : 0 < Nat.card (N : Subgroup G) := Nat.card_pos
    have two := hp.two_le
    nlinarith
  exact ⟨first, order_of_index hp hG hm _ (IsPGroup.iff_card.mp N.isPGroup) first⟩

/-- Atom: `grp.sylow.normal-sylow-index.proof-p-element-from-the-quotient`. An element `aN` of
order `p` comes from a `p`-element `a`, which lies in the normal Sylow subgroup `N`. -/
theorem by_a_p_element {p n m : ℕ} (hp : p.Prime) (hG : Nat.card G = p ^ n * m)
    (hm : ¬ p ∣ m) (N : Sylow p G) (hN : (N : Subgroup G).Normal) :
    ¬ p ∣ (N : Subgroup G).index ∧ Nat.card (N : Subgroup G) = p ^ n := by
  have := Fact.mk hp
  have first : ¬ p ∣ (N : Subgroup G).index := by
    intro h
    rw [index_eq_card] at h
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ (N : Subgroup G)) p h
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (N : Subgroup G) x
    -- a ^ p lies in N
    have ap : a ^ p ∈ (N : Subgroup G) := by
      rw [← QuotientGroup.eq_one_iff]
      have := pow_orderOf_eq_one (QuotientGroup.mk' (N : Subgroup G) a)
      rw [hx, ← map_pow] at this
      exact this
    -- a is a p-element
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp N.isPGroup
    have power : a ^ p ^ (k + 1) = 1 := by
      have d : orderOf (a ^ p) ∣ p ^ k := hk ▸ Subgroup.orderOf_dvd_natCard _ ap
      rw [pow_succ', pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.1 d
    have pa : IsPGroup p (zpowers a) := by
      obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one power)
      exact IsPGroup.of_card ((Nat.card_zpowers a).trans hj)
    -- the normal Sylow subgroup contains every p-element
    obtain ⟨Q, hQ⟩ := pa.exists_le_sylow
    have := N.unique_of_normal hN
    have aN : a ∈ (N : Subgroup G) := by
      rw [← Subsingleton.elim Q N]
      exact hQ (mem_zpowers a)
    rw [show QuotientGroup.mk' (N : Subgroup G) a = 1 from (QuotientGroup.eq_one_iff a).2 aN,
      orderOf_one] at hx
    exact hp.one_lt.ne hx
  exact ⟨first, order_of_index hp hG hm _ (IsPGroup.iff_card.mp N.isPGroup) first⟩

end Arche.Lessons.Catalogue.Sylow.NormalSylowFullOrder

import Arche.Lessons.PGroups.CentralQuotientPSquared
import Arche.Lessons.PGroups.MaximalSubgroupCount

namespace Arche.Lessons.Astra.PgroupsClassTwoAndOrderPCubed1.Shape

open Subgroup Arche.Lessons.PGroups
variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G]

theorem center_card (card : Nat.card G = p ^ 3) (nab : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (center G) = p := by
  obtain ⟨k,hk,hz⟩ := IsPGroup.card_center_eq_prime_pow card (by decide)
  suffices k = 1 by rw [hz,this,pow_one]
  by_contra hn
  have div : Nat.card (G ⧸ center G) ∣ p := by
    apply (mul_dvd_mul_iff_right (pow_ne_zero 2 hp.out.ne_zero)).mp
    rw [show p * p^2 = p^3 by ring, ← card,
      (center G).card_eq_card_quotient_mul_card_subgroup,hz]
    exact Nat.mul_dvd_mul_left _ (pow_dvd_pow p (by omega))
  let := isCyclic_of_card_dvd_prime div
  exact nab (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm

theorem center_index (card : Nat.card G = p ^ 3) (nab : ¬ ∀ a b : G, a * b = b * a) :
    (center G).index = p^2 := by
  have e := (center G).index_mul_card
  rw [center_card card nab,card] at e
  exact Nat.eq_of_mul_eq_mul_right hp.out.pos (e.trans (pow_succ p 2))

theorem certificate (card : Nat.card G = p ^ 3) (nab : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (center G) = p ∧ commutator G = center G ∧ frattini G = center G ∧
    Nonempty ((G ⧸ center G) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) ∧
    (∀ x : G, x ^ p ∈ center G) ∧
    Nat.card {M : Subgroup G // IsCoatom M} = p + 1 ∧
    (∀ M : Subgroup G, IsCoatom M ↔ Nat.card M = p ^ 2) ∧
    (∀ M : Subgroup G, IsCoatom M → M.Normal ∧ center G ≤ M ∧ IsMulCommutative M) := by
  let : Finite G := Nat.finite_of_card_ne_zero (card.trans_ne (pow_ne_zero _ hp.out.ne_zero))
  have pg := IsPGroup.of_card card
  have hz := center_card card nab
  have idx := center_index card nab
  have plane := CentralQuotientPSquared.quotient_iso idx
  have powers := CentralQuotientPSquared.pow_mem idx
  have le := CentralQuotientPSquared.derived_le idx
  have derived : commutator G = center G := by
    apply eq_of_le_of_card_ge le
    have d := card_dvd_of_le le
    rw [hz] at d ⊢
    rcases (Nat.dvd_prime hp.out).mp d with e|e
    · have h := (commutator_eq_bot_iff G).mp ((card_le_one_iff_eq_bot _).mp e.le)
      exact (nab h.is_comm.comm).elim
    · exact e.ge
  have phi : frattini G = center G := by
    apply le_antisymm (FrattiniQuotient.frattini_le _ powers le)
    rw [← derived]
    exact FrattiniQuotient.commutator_le_frattini pg
  have rank : Group.rank G = 2 := by
    apply Nat.pow_right_injective hp.out.two_le
    change p ^ Group.rank G = p ^ 2
    rw [← AutOnFrattiniQuotient.index_eq pg,phi,idx]
  have count := (MaximalSubgroupCount.hyperplanes_of_the_frattini_quotient pg).2.2.1.2
  have hn : Group.IsNilpotent G := pg.isNilpotent
  have maximal (M : Subgroup G) : IsCoatom M ↔ Nat.card M = p ^ 2 := by
    rw [pg.isCoatom_iff_index_eq_prime]
    have e := M.card_mul_index
    rw [card,pow_succ] at e
    constructor
    · intro h
      rw [h] at e
      exact Nat.eq_of_mul_eq_mul_right hp.out.pos e
    · intro h
      rw [h] at e
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos _) e
  refine ⟨hz,derived,phi,plane,powers,?_,maximal,?_⟩
  · rw [count,rank]
    simp [Finset.sum_range_succ,add_comm]
  · intro M hM
    exact ⟨Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM,
      phi ▸ frattini_le_coatom hM,
      IsPGroup.isMulCommutative_of_card_eq_prime_sq ((maximal M).mp hM)⟩

end Arche.Lessons.Astra.PgroupsClassTwoAndOrderPCubed1.Shape

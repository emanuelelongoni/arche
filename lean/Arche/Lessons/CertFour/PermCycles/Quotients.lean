import Mathlib
import Arche.Lessons.Cosets.Statements.ProductFormula
import Arche.Lessons.Cosets.Statements.IndexMultiplicative

namespace Arche.Lessons.CertFour.PermCycles.Quotients

open scoped Pointwise

variable {G : Type*} [Group G]

/-- The subgroup `{e, (1 2)}` of `S_3` and the transposition `(1 3)`, with labels `0, 1, 2`. -/
theorem example_in_S3 : ∃ H : Subgroup (Equiv.Perm (Fin 3)),
    (H : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1} ∧
      H.index = 3 ∧ orderOf (Equiv.swap (0 : Fin 3) 2) = 2 ∧ Equiv.swap (0 : Fin 3) 2 ∉ H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H : Subgroup (Equiv.Perm (Fin 3)) :=
    { carrier := {1, Equiv.swap 0 1}
      one_mem' := by simp
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp
      inv_mem' := by
        rintro a (rfl | rfl) <;> simp }
  have card : Nat.card H = 2 := by
    change Set.ncard ({1, Equiv.swap 0 1} : Set (Equiv.Perm (Fin 3))) = 2
    exact Set.ncard_pair (by decide)
  refine ⟨H, rfl, ?_, orderOf_eq_prime (by decide) (by decide), ?_⟩
  · have h := H.card_mul_index
    rw [card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at h
    have : (3 : ℕ).factorial = 6 := rfl
    omega
  · change ¬ (Equiv.swap (0 : Fin 3) 2 = 1 ∨ Equiv.swap (0 : Fin 3) 2 = Equiv.swap 0 1)
    decide

/-- Source: grp.permutations.orders-in-a-quotient.proof-the-order-of-the-image-divides-both.
Finite order is `0 < orderOf x`, finite index is `N.index ≠ 0`. -/
theorem imageOrderDividesBoth (N : Subgroup G) [N.Normal] (_finIndex : N.index ≠ 0) :
    (∀ x : G, 0 < orderOf x → (orderOf x).Coprime N.index → x ∈ N) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ N.index →
      (∀ x : G, (∃ a, orderOf x = p ^ a) → x ∈ N) ∧
      (Finite G →
        (∀ P : Subgroup G, (∃ b, Nat.card P = p ^ b) → P ≤ N) ∧
        ∀ c, p ^ c ∣ Nat.card G → p ^ c ∣ Nat.card N)) ∧
    -- normality cannot be dropped
    ∃ H : Subgroup (Equiv.Perm (Fin 3)), (H : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1} ∧
      H.index = 3 ∧ orderOf (Equiv.swap (0 : Fin 3) 2) = 2 ∧ Equiv.swap (0 : Fin 3) 2 ∉ H := by
  have lemma1 (x : G) (co : (orderOf x).Coprime N.index) : x ∈ N := by
    let t := orderOf (x : G ⧸ N)
    have tk : t ∣ orderOf x := by
      apply orderOf_dvd_of_pow_eq_one
      rw [← QuotientGroup.mk_pow, pow_orderOf_eq_one, QuotientGroup.mk_one]
    have td : t ∣ N.index := orderOf_dvd_natCard (x : G ⧸ N)
    have t1 : t = 1 := Nat.dvd_one.mp (co ▸ Nat.dvd_gcd tk td)
    exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp t1)
  refine ⟨fun x _ => lemma1 x, fun p hp hd => ?_, example_in_S3⟩
  have powers (x : G) (hx : ∃ a, orderOf x = p ^ a) : x ∈ N := by
    obtain ⟨a, ha⟩ := hx
    exact lemma1 x (ha ▸ Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hp).mpr hd))
  refine ⟨powers, fun _ => ⟨?_, ?_⟩⟩
  · rintro P ⟨b, hb⟩ x hx
    apply powers x
    have h : orderOf x ∣ p ^ b := by
      have := orderOf_dvd_natCard (⟨x, hx⟩ : P)
      rwa [hb, Subgroup.orderOf_mk] at this
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp h
    exact ⟨a, ha⟩
  · intro c hc
    rw [← N.card_mul_index] at hc
    exact (Nat.Coprime.pow_left c ((Nat.Prime.coprime_iff_not_dvd hp).mpr hd)).dvd_of_dvd_mul_right hc

/-- Source: grp.permutations.orders-in-a-quotient.proof-count-the-cosets-inside-the-product. -/
theorem countCosetsInsideTheProduct [Finite G] (N : Subgroup G) [N.Normal] (x : G)
    (co : (orderOf x).Coprime N.index) : x ∈ N := by
  let H := Subgroup.zpowers x
  -- `HN` is a subgroup
  let J := H ⊔ N
  have hJ : (J : Set G) = (H : Set G) * (N : Set G) := Subgroup.mul_normal H N
  have NJ : N ≤ J := le_sup_right
  have HJ : H ≤ J := le_sup_left
  let t := N.relIndex J
  -- the product formula
  have card : t * Nat.card (H ⊓ N : Subgroup G) = orderOf x := by
    have f := ((Cosets.Statements.ProductFormula.productFormula H N).2.2.2
      inferInstance inferInstance).1
    rw [← hJ] at f
    have dv : Nat.card (H ⊓ N : Subgroup G) ∣ Nat.card H * Nat.card N :=
      (Subgroup.card_dvd_of_le inf_le_left).mul_right _
    have f' : Nat.card J * Nat.card (H ⊓ N : Subgroup G) = Nat.card H * Nat.card N := by
      change (J : Set G).ncard * _ = _
      rw [f, Nat.div_mul_cancel dv]
    have split : Nat.card N * t = Nat.card J := by
      have := (N.subgroupOf J).card_mul_index
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe NJ).toEquiv] at this
    have pos : 0 < Nat.card N := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [← mul_assoc, split, f', Nat.card_zpowers, mul_comm]
  have tk : t ∣ orderOf x := ⟨_, card.symm⟩
  -- the tower law for `N ≤ HN ≤ G`
  have td : t ∣ N.index :=
    ⟨J.index, (((Cosets.Statements.IndexMultiplicative.indexMultiplicative J N NJ).2.2.1
      inferInstance).2.2.2).trans (mul_comm _ _)⟩
  have t1 : t = 1 := Nat.dvd_one.mp (co ▸ Nat.dvd_gcd tk td)
  have JN : J ≤ N := Subgroup.relIndex_eq_one.mp t1
  exact JN (HJ (Subgroup.mem_zpowers x))

end Arche.Lessons.CertFour.PermCycles.Quotients

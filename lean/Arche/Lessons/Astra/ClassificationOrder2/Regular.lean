import Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1.Sign

namespace Arche.Lessons.Astra.ClassificationOrder2.Regular

open Arche.Lessons.Astra.ExtensionsBurnsideNormalComplement1

theorem regular {G : Type*} [Group G] {m : ℕ} (hG : Nat.card G = 2 * m) (hm : Odd m) :
    ∃ K : Subgroup G, K.Normal ∧ K.index = 2 ∧ Nat.card K = m ∧
    (∀ x : G, x ∈ K ↔ Odd (orderOf x)) ∧
    (∀ L : Subgroup G, Nat.card L = m → L = K) ∧
    (∀ α : G ≃* G, K.map α.toMonoidHom = K) ∧
    (∀ x : G, x ∉ K → Even (orderOf x)) := by
  classical
  have : Finite G := Nat.finite_of_card_ne_zero (hG.symm ▸ mul_ne_zero two_ne_zero hm.pos.ne')
  let := Fintype.ofFinite G
  let := Fact.mk Nat.prime_two
  obtain ⟨b,hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ dvd_mul_right 2 m)
  let ε : G →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom G G)
  -- Sign.negative counts cycles of the fixed-point-free regular permutation.
  have minus : ε b = -1 := Sign.negative b (hb.symm ▸ even_two)
    (by rw [hb,hG,Nat.mul_div_cancel_left _ two_pos]; exact hm)
  have onto : Function.Surjective ε := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1,map_one ε⟩
    · exact ⟨b,minus⟩
  have idx : ε.ker.index = 2 := by
    rw [Subgroup.index, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ε onto).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_units_int]
  have size : Nat.card ε.ker = m := by
    have eq := ε.ker.card_mul_index
    rw [idx,hG] at eq
    omega
  have outside (x : G) (hx : x ∉ ε.ker) : Even (orderOf x) := by
    have ex := (Int.units_eq_one_or (ε x)).resolve_left hx
    have pow : ε x ^ orderOf x = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
    rw [ex] at pow
    exact (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp pow
  have mem (x : G) : x ∈ ε.ker ↔ Odd (orderOf x) := by
    refine ⟨fun hx => Odd.of_dvd_nat hm ((ε.ker.orderOf_dvd_natCard hx).trans size.dvd), ?_⟩
    exact fun ho => by_contra fun hn => Nat.not_even_iff_odd.mpr ho (outside x hn)
  refine ⟨ε.ker, inferInstance, idx, size, mem, ?_, ?_, outside⟩
  · intro L hl
    have iL : L.index = 2 := by
      apply Nat.mul_left_cancel hm.pos
      rw [← hl, L.card_mul_index, hG, hl, mul_comm]
    have : L.Normal := Subgroup.normal_of_index_eq_two iL
    -- In the quotient, the order divides both the original order and two.
    have le : ε.ker ≤ L := fun x hx => Sign.odd_mem L iL ((mem x).mp hx)
    exact (Subgroup.eq_of_le_of_card_ge le (by rw [size,hl])).symm
  · intro α
    apply le_antisymm
    · rintro x ⟨y,hy,rfl⟩
      rw [mem, orderOf_injective α.toMonoidHom α.injective]
      exact (mem y).mp hy
    · intro x hx
      refine ⟨α.symm x, (mem _).mpr ?_, α.apply_symm_apply x⟩
      rw [← orderOf_injective α.toMonoidHom α.injective, MulEquiv.coe_toMonoidHom,
        α.apply_symm_apply]
      exact (mem x).mp hx

end Arche.Lessons.Astra.ClassificationOrder2.Regular

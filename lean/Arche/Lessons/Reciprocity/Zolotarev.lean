import Mathlib

namespace Arche.Lessons.Reciprocity.Zolotarev
open Finset
variable {p : ℕ} [hp : Fact p.Prime]

open Equiv Equiv.Perm

/-- nt.reciprocity.zolotarev.proof -/
theorem zolotarev (ho : Odd p) (a : ℤ) (ha : (a : ZMod p) ≠ 0) :
    ((sign (Equiv.mulLeft₀ (a : ZMod p) ha) : ℤˣ) : ℤ) = legendreSym p a := by
  let u := Units.mk0 (a : ZMod p) ha
  let d := orderOf u
  let σ := Equiv.mulLeft₀ (a : ZMod p) ha
  have hd : 0 < d := orderOf_pos u
  have dv : d ∣ p - 1 := by
    simpa [ZMod.card_units_eq_totient, Nat.totient_prime hp.out] using
      (orderOf_dvd_card : orderOf u ∣ Fintype.card (ZMod p)ˣ)
  have he := Nat.odd_iff.mp ho
  have hp2 := hp.out.two_le
  have : Fact (2 < p) := ⟨by omega⟩
  have de (n : ℕ) : d ∣ n ↔ (a : ZMod p) ^ n = 1 := by
    rw [show d = orderOf u from rfl, orderOf_dvd_iff_pow_eq_one, Units.ext_iff]
    simp [u]
  -- Step 1. Return times at each nonzero x.
  have zero : σ 0 = 0 := mul_zero _
  have returns (x : ZMod p) (hx : x ≠ 0) (n : ℕ) :
      (σ ^ n) x = x ↔ d ∣ n := by
    have act : (σ ^ n) x = (a : ZMod p) ^ n * x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, ih, pow_succ', mul_assoc]
        rfl
    rw [act, de, mul_eq_right₀ hx]
  let q := (p - 1) / d
  have count : d * q = p - 1 := Nat.mul_div_cancel' dv
  -- Step 2. Singleton cycles are omitted by cycleType.
  have parity : (sign σ : ℤ) = (-1 : ℤ) ^ q := by
    by_cases h : (a : ZMod p) = 1
    · have hσ : σ = 1 := by
        ext x
        change (a : ZMod p) * x = x
        rw [h, one_mul]
      have dm := (de 1).mpr (by simpa using h)
      have dq := Nat.eq_one_of_dvd_one dm
      rw [dq, one_mul] at count
      rw [hσ, map_one, neg_one_pow_eq_pow_mod_two, show q % 2 = 0 by omega]
      simp
    have supp : σ.supportFinset = univ.erase 0 := by
      ext x
      simp only [mem_supportFinset_iff, mem_erase, mem_univ, and_true]
      change (a : ZMod p) * x ≠ x ↔ _
      constructor
      · rintro ne rfl
        exact ne (mul_zero _)
      · exact fun hx eq => h ((mul_eq_right₀ hx).mp eq)
    have size : σ.cycleType.sum = p - 1 := by
      rw [sum_cycleType, supp, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    have lengths : ∀ n ∈ σ.cycleType, n = d := by
      intro n hn
      obtain ⟨c,t,eq,dis,cy,rfl⟩ := mem_cycleType_iff.mp hn
      have cy' := cy
      obtain ⟨x,hx,_⟩ := cy'
      have tx := (dis x).resolve_left hx
      have nx : x ≠ 0 := by
        rintro rfl
        rw [eq, Perm.mul_apply, tx] at zero
        exact hx zero
      have same (k : ℕ) : (σ ^ k) x = (c ^ k) x := by
        have tk : (t ^ k) x = x := by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', Perm.mul_apply, ih, tx]
        rw [eq, dis.commute.mul_pow, Perm.mul_apply, tk]
      rw [← cy.orderOf]
      apply Nat.dvd_antisymm
      · exact orderOf_dvd_iff_pow_eq_one.mpr (cy.pow_eq_one_iff.mpr
          ⟨x,hx, by rw [← same, returns x nx]⟩)
      · rw [← returns x nx, same, pow_orderOf_eq_one, Perm.one_apply]
    have cnt : σ.cycleType.card = q := by
      have e := Multiset.eq_replicate_of_mem lengths
      conv_lhs at size => rw [e, Multiset.sum_replicate, smul_eq_mul, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hd (size.trans count.symm)
    rw [sign_of_cycleType, size, cnt, Units.val_pow_eq_pow_val]
    change (-1 : ℤ) ^ (p - 1 + q) = _
    rw [pow_add, (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1)).mpr
      (Nat.even_iff.mpr (by omega)), one_mul]
  -- Step 3. Halve the group order and apply Euler.
  have half : Even q ↔ d ∣ p / 2 := by
    constructor
    · rintro ⟨k,hk⟩
      rw [hk, mul_add] at count
      exact ⟨k, by omega⟩
    · rintro ⟨k,hk⟩
      exact ⟨k, Nat.eq_of_mul_eq_mul_left hd (by rw [mul_add]; omega)⟩
  rw [de, ← legendreSym.eq_pow] at half
  -- Step 4. Compare the two signs.
  rw [parity]
  rcases legendreSym.eq_one_or_neg_one p ha with h | h <;> rw [h] at half ⊢
  · exact (half.mpr (by simp)).neg_one_pow
  · exact (Nat.not_even_iff_odd.mp (fun e => ZMod.neg_one_ne_one
      (by simpa using half.mp e : (-1 : ZMod p) = 1))).neg_one_pow

end Arche.Lessons.Reciprocity.Zolotarev

import Mathlib

namespace Arche.Lessons.Complexity.MillerRabin

open Finset
def passes {n : ℕ} (a : ZMod n) (s m : ℕ) :=
  a^m = 1 ∨ ∃ i < s, a^(2^i*m) = -1

/-- logic.complexity.miller-rabin.proof (a). Take the last nonidentity power. -/
theorem primeCase {n : ℕ} [Fact n.Prime] (s m : ℕ) (fac : n-1 = 2^s*m)
    (a : ZMod n) (ha : a ≠ 0) : passes a s m := by
  have last := ZMod.pow_card_sub_one_eq_one ha
  rw [fac] at last
  by_cases first : a^m = 1
  · exact .inl first
  right
  let S := (range (s+1)).filter fun i => a^(2^i*m) ≠ 1
  have ne : S.Nonempty := ⟨0,by simp [S,first]⟩
  let i := S.max' ne
  obtain ⟨h,bad⟩ := mem_filter.mp (S.max'_mem ne)
  have lt : i < s := by
    have le : i < s+1 := mem_range.mp h
    have diff : i ≠ s := fun eq => bad (by simpa only [show S.max' ne = s from eq] using last)
    omega
  have good : a^(2^(i+1)*m) = 1 := by
    by_contra fail
    have mem : i+1 ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),fail⟩
    exact (Nat.not_succ_le_self i) (le_max' S _ mem)
  rw [show 2^(i+1)*m = 2^i*m*2 by ring, pow_mul] at good
  exact ⟨i,lt,(sq_eq_one_iff.mp good).resolve_left bad⟩

/-- logic.complexity.miller-rabin.proof, step 2. Bound the index at every prime divisor. -/
theorem indexBound {n p : ℕ} [Fact p.Prime] (hp : p ∣ n) (odd : 2 < p)
    (a : ZMod n) (m i : ℕ) (h : a^(2^i*m) = -1) : 2^(i+1) ∣ p-1 := by
  let x := ZMod.castHom hp (ZMod p) (a^m)
  have hx : x^(2^i) = -1 := by
    unfold x
    rw [← map_pow, ← pow_mul, mul_comm m, h, map_neg, map_one]
  have two : (2 : ZMod p) ≠ 0 := by
    have v := ZMod.val_natCast_of_lt odd
    norm_num at v
    intro e
    rw [e, ZMod.val_zero] at v
    omega
  have bad : x^(2^i) ≠ 1 := by
    rw [hx]
    intro e
    apply two
    have t := neg_add_cancel (1 : ZMod p)
    rw [e] at t
    simpa [one_add_one_eq_two] using t
  have good : x^(2^(i+1)) = 1 := by rw [pow_succ, pow_mul, hx]; norm_num
  have ord : orderOf x = 2^(i+1) := orderOf_eq_prime_pow bad good
  have nz : x ≠ 0 := by
    intro e
    rw [e, zero_pow (by positivity)] at good
    exact zero_ne_one good
  rw [← ord]
  exact ZMod.orderOf_dvd_card_sub_one nz


def common (n i : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → 2^(i+1) ∣ p-1

/-- logic.complexity.miller-rabin.proof, step 2. Construct the maximal shared
index ν−1 and put all passing residues in the indicated set of units. -/
theorem containment {n s m : ℕ} (hn : 3 ≤ n) (odd : Odd n) (hm : Odd m) :
    ∃ j, common n j ∧ (∀ i, common n i → i ≤ j) ∧
      ∀ a : ZMod n, passes a s m → IsUnit a ∧
        (a^(2^j*m) = 1 ∨ a^(2^j*m) = -1) := by
  classical
  have large (p : ℕ) (pr : p.Prime) (d : p ∣ n) : 2 < p := by
    have ne : p ≠ 2 := by
      intro eq
      subst p
      obtain ⟨k,hk⟩ := odd
      omega
    have := pr.two_le
    omega
  let S := (range n).filter (common n)
  have init : common n 0 := by
    intro p pr d
    obtain ⟨k,h⟩ := pr.odd_of_ne_two (large p pr d).ne'
    exact ⟨k,by norm_num; omega⟩
  have ne : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),init⟩⟩
  let j := S.max' ne
  have maximal (i : ℕ) (h : common n i) : i ≤ j := by
    have pr := Nat.minFac_prime (by omega : n ≠ 1)
    have d := Nat.minFac_dvd n
    have b := large _ pr d
    have l := Nat.le_of_dvd (by omega : 0 < n.minFac-1) (h _ pr d)
    have u := Nat.le_of_dvd (by omega : 0 < n) d
    have v := Nat.lt_two_pow_self (n := i+1)
    exact le_max' S i (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩)
  refine ⟨j,(mem_filter.mp (S.max'_mem ne)).2,maximal,?_⟩
  intro a pass
  have mp : 0 < m := hm.pos
  rcases pass with one | ⟨i,_,minus⟩
  · exact ⟨IsUnit.of_pow_eq_one one mp.ne',.inl (by
      rw [mul_comm, pow_mul, one, one_pow])⟩
  have unit : IsUnit a := IsUnit.of_pow_eq_one
    (show a^((2^i*m)*2) = 1 by rw [pow_mul,minus]; norm_num) (by positivity)
  have le := maximal i (by
    intro p pr d
    let inst : Fact p.Prime := ⟨pr⟩
    exact indexBound d (large p pr d) a m i minus)
  refine ⟨unit,?_⟩
  rcases le.eq_or_lt with eq | lt
  · exact .inr (eq ▸ minus)
  left
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le lt
  rw [hk, pow_add, pow_succ, show 2^i * 2 * 2^k * m = (2^i*m)*2*2^k by ring,
    pow_mul, pow_mul, minus]
  norm_num

/-- logic.complexity.miller-rabin.proof, step 4. The exceptional modulus. -/
theorem nine (a : ZMod 9) : passes a 3 1 ↔ a = 1 ∨ a = 8 := by
  have small : passes a 3 1 ↔ a^1 = 1 ∨ a^(2^0*1) = -1 ∨
      a^(2^1*1) = -1 ∨ a^(2^2*1) = -1 := by
    unfold passes
    rw [show 3 = Nat.succ 2 by rfl, Nat.exists_lt_succ_right,
      Nat.exists_lt_succ_right, Nat.exists_lt_succ_right]
    simp [or_assoc]
  rw [small]
  clear small
  revert a
  decide

end Arche.Lessons.Complexity.MillerRabin

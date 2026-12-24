import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

/-! Auxiliary facts on rising products `(a)_k = a (a+1) ⋯ (a+k-1)` for the files on
hypergeometric sums. No atom is certified here. -/

namespace Arche.Lessons.Hypergeometric.SharedB
open Finset

section Ring
variable {R : Type*} [CommRing R]

/-- The rising product `(a)_k`. -/
def rise (a : R) (k : ℕ) : R := ∏ i ∈ range k, (a + i)

@[simp] lemma rise_zero (a : R) : rise a 0 = 1 := prod_range_zero _

lemma rise_succ (a : R) (k : ℕ) : rise a (k+1) = rise a k * (a + k) :=
  prod_range_succ _ _

lemma rise_add (a : R) (k j : ℕ) : rise a (k+j) = rise a k * rise (a+k) j := by
  rw [rise, prod_range_add]
  congr 1
  exact prod_congr rfl fun i _ => by push_cast; ring

/-- `(c)_m = (c)_k (c+k)_{m-k}`. -/
lemma rise_split (c : R) {k m : ℕ} (h : k ≤ m) :
    rise c m = rise c k * rise (c+k) (m-k) := by
  rw [← rise_add, Nat.add_sub_cancel' h]

/-- `(c+k)_{j+1} = (c+k) (c+k+1)_j`. -/
lemma rise_succ' (a : R) (k : ℕ) : rise a (k+1) = a * rise (a+1) k := by
  rw [add_comm, rise_add]
  simp [rise]

lemma rise_one (k : ℕ) : rise (1 : R) k = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih => rw [rise_succ, ih, Nat.factorial_succ]; push_cast; ring

/-- `(n+1)_k = (n+k)! / n!`. -/
lemma rise_nat (n k : ℕ) : (n.factorial : R) * rise ((n:R)+1) k = (n+k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rise_succ, ← mul_assoc, ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast; ring

/-- `(-m)_k = (-1)^k k! binom(m,k)`. It is `0` for `k > m`. -/
lemma rise_neg (m k : ℕ) :
    rise (-(m:R)) k = (-1)^k * k.factorial * m.choose k := by
  have h : rise (-(m:R)) k = (-1)^k * m.descFactorial k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [rise_succ, ih, Nat.descFactorial_succ]
      rcases le_or_gt k m with h | h
      · push_cast [Nat.cast_sub h]; ring
      · simp [Nat.descFactorial_of_lt h]
  rw [h, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; ring

/-- `(1-y-k)_k = (-1)^k (y)_k`. -/
lemma rise_reflect (y : R) (k : ℕ) : rise (1-y-k) k = (-1)^k * rise y k := by
  rw [rise, ← prod_range_reflect, rise, ← card_range k, ← prod_const, card_range,
    ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have : i + 1 ≤ k := mem_range.mp hi
  rw [show k - 1 - i = k - (i+1) by omega, Nat.cast_sub this]
  push_cast; ring

end Ring

/-- `(c)_m` is not `0` if `c` is none of `0, -1, …, -(m-1)`, and conversely. -/
lemma rise_ne_zero {K : Type*} [Field K] {c : K} {m : ℕ} :
    rise c m ≠ 0 ↔ ∀ i < m, c ≠ -(i:K) := by
  simp [rise, prod_ne_zero_iff, add_eq_zero_iff_eq_neg]

/-! ### Binomial coefficients for all integers `k` -/

/-- `binom(n,k)` for `n ≥ 0` and an integer `k`; it is 0 for `k < 0` (and for `k > n`). -/
def B (n : ℕ) (k : ℤ) : ℚ := if 0 ≤ k then n.choose k.toNat else 0

/-- `1/m!` for an integer `m`, with the value 0 for `m < 0`. -/
def ifac (m : ℤ) : ℚ := if 0 ≤ m then 1 / m.toNat.factorial else 0

@[simp] lemma B_natCast (n k : ℕ) : B n k = n.choose k := by simp [B]

lemma B_neg {n : ℕ} {k : ℤ} (h : k < 0) : B n k = 0 := ite_eq_right (not_le.mpr h)

lemma B_large {n : ℕ} {k : ℤ} (h : n < k) : B n k = 0 := by
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
  rw [B_natCast, Nat.choose_eq_zero_of_lt (by exact_mod_cast h), Nat.cast_zero]

/-- The rule `binom(n,k) = binom(n,n-k)` for all integers `k`. -/
lemma B_symm (n : ℕ) {k l : ℤ} (h : k + l = n) : B n k = B n l := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [B_neg hk, B_large (by omega)]
  rcases lt_or_ge l 0 with hl | hl
  · rw [B_neg hl, B_large (by omega)]
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hl
  rw [B_natCast, B_natCast, Nat.choose_symm_of_eq_add (show n = i + j by omega)]

/-- `1/m! = (m+1)/(m+1)!` for all integers `m`. -/
lemma ifac_succ (m : ℤ) : ifac m = (m+1) * ifac (m+1) := by
  rcases lt_trichotomy m (-1) with h | rfl | h
  · rw [ifac, ite_eq_right (by omega), ifac, ite_eq_right (by omega), mul_zero]
  · simp [ifac]
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
    have h1 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have h2 : (j+1 : ℚ) ≠ 0 := by positivity
    rw [ifac, ite_eq_left (by omega), ifac, ite_eq_left (by omega),
      show ((j:ℤ)+1).toNat = j+1 by omega, Int.toNat_natCast, Nat.factorial_succ]
    push_cast
    field_simp

/-- `binom(n,k) = n!/(k! (n-k)!)` for all integers `k`. -/
lemma B_eq (n : ℕ) {k l : ℤ} (h : k + l = n) : B n k = n.factorial * ifac k * ifac l := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [B_neg hk, ifac, ite_eq_right (not_le.mpr hk)]; ring
  rcases lt_or_ge l 0 with hl | hl
  · rw [B_large (by omega), ifac.eq_1 l, ite_eq_right (not_le.mpr hl), mul_zero]
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hl
  have hn : n = i+j := by omega
  subst hn
  rw [B_natCast, Nat.cast_choose ℚ (Nat.le_add_right i j), Nat.add_sub_cancel_left]
  simp only [ifac, Int.natCast_nonneg, ite_true, Int.toNat_natCast]
  field_simp

/-- The special case `a = b = c = n` of a sum over all integers, with its bounds. -/
lemma cubes {v : ℕ → ℕ → ℕ → ℚ} (h : ∀ a b c : ℕ, ∑ᶠ k : ℤ,
      (-1:ℚ)^k * B (a+b) (a+k) * B (b+c) (b+k) * B (c+a) (c+k) = v a b c) (n : ℕ) :
    ∑ k ∈ Icc (-(n:ℤ)) n, (-1:ℚ)^k * ((2*n).choose (n+k).toNat : ℚ)^3 = v n n n := by
  rw [← h, finsum_eq_sum_of_support_subset (s := Icc (-(n:ℤ)) n)]
  · apply sum_congr rfl
    intro k hk
    have hk : 0 ≤ (n:ℤ)+k := by have := mem_Icc.mp hk; omega
    rw [B, ite_eq_left hk, two_mul]; ring
  · intro k hk
    by_contra hk'
    apply hk
    have : (n:ℤ)+k < 0 ∨ (n+n:ℕ) < (n:ℤ)+k := by
      simp only [coe_Icc, Set.mem_Icc] at hk'; omega
    rcases this with h | h
    · simp [B_neg h]
    · simp [B_large h]

end Arche.Lessons.Hypergeometric.SharedB

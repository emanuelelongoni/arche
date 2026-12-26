import Mathlib

/-! Rational roots of monic polynomials by small powers
(`nt.approx.rational-root.proof-by-small-powers`). -/

namespace Arche.Lessons.Next.N5Irrational.RationalRoot
open Finset

/-- The combinations of `1, r, …, r^(n-1)` with integer coefficients. -/
def Comb (r : ℚ) (n : ℕ) : Submodule ℤ ℚ := Submodule.span ℤ ((fun j => r ^ j) '' Set.Iio n)

/-- Step 1: every power of a root is a combination of the first `n` powers. -/
lemma powers {n : ℕ} {c : ℕ → ℤ} {r : ℚ}
    (h : r ^ n + ∑ i ∈ range n, (c i : ℚ) * r ^ i = 0) (k : ℕ) : r ^ k ∈ Comb r n := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases lt_or_ge k n with hk | hk
    · exact Submodule.subset_span ⟨k, hk, rfl⟩
    · have e : r ^ k = -∑ i ∈ range n, c i • r ^ (k - n + i) := by
        have : r ^ k = r ^ (k - n) * r ^ n := by rw [← pow_add]; congr 1; omega
        rw [this, eq_neg_of_add_eq_zero_left h, mul_neg, mul_sum]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [zsmul_eq_mul, pow_add]; ring
      rw [e]
      refine neg_mem (sum_mem fun i hi => Submodule.smul_mem _ _ (ih _ ?_))
      have := mem_range.mp hi; omega

/-- Step 2: all numbers `b^(n-1) (r-m)^k` are integers. -/
lemma cleared {n : ℕ} {c : ℕ → ℤ} {r : ℚ}
    (h : r ^ n + ∑ i ∈ range n, (c i : ℚ) * r ^ i = 0) {a b : ℤ} (hb : 1 ≤ b) (hr : r = a / b)
    (m : ℤ) (k : ℕ) : ∃ z : ℤ, (b : ℚ) ^ (n - 1) * (r - m) ^ k = z := by
  have mem : (r - m) ^ k ∈ Comb r n := by
    rw [sub_eq_add_neg, add_pow]
    refine sum_mem fun i _ => ?_
    have : r ^ i * (-(m : ℚ)) ^ (k - i) * (k.choose i : ℚ)
        = ((-m) ^ (k - i) * (k.choose i : ℤ)) • r ^ i := by
      rw [zsmul_eq_mul]; push_cast; ring
    rw [this]
    exact Submodule.smul_mem _ _ (powers h i)
  have b0 : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  generalize (r - (m : ℚ)) ^ k = y at mem ⊢
  induction mem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    have hj' : j < n := hj
    refine ⟨a ^ j * b ^ (n - 1 - j), ?_⟩
    have : (b : ℚ) ^ (n - 1) = b ^ (n - 1 - j) * b ^ j := by rw [← pow_add]; congr 1; omega
    simp only [hr, this, div_pow]; push_cast; field_simp
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx; obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [mul_add, hu, hv]; push_cast; rfl⟩
  | smul t x _ hx =>
    obtain ⟨u, hu⟩ := hx
    exact ⟨t * u, by rw [zsmul_eq_mul, mul_left_comm, hu]; push_cast; rfl⟩

/-- `nt.approx.rational-root.proof-by-small-powers`. For a rational root `r` of the polynomial
`X^n + c_(n-1) X^(n-1) + ⋯ + c_0` with integer coefficients: if `r = a/b`, then all numbers
`b^(n-1) (r-m)^k` are integers; and `r` is an integer that divides `c_0`. -/
theorem rationalRoot (n : ℕ) (hn : 1 ≤ n) (c : ℕ → ℤ) (r : ℚ)
    (h : r ^ n + ∑ i ∈ range n, (c i : ℚ) * r ^ i = 0) :
    (∀ a b : ℤ, 1 ≤ b → r = a / b → ∀ (m : ℤ) (k : ℕ),
      ∃ z : ℤ, (b : ℚ) ^ (n - 1) * (r - m) ^ k = z) ∧
    ∃ z : ℤ, r = z ∧ z ∣ c 0 := by
  refine ⟨fun a b hb hr m k => cleared h hb hr m k, ?_⟩
  -- Step 3
  have whole : ∃ z : ℤ, r = z := by
    by_contra hz
    push Not at hz
    have lo : 0 < r - ⌊r⌋ := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le r) (hz _).symm)
    have hi : r - ⌊r⌋ < 1 := by linarith [Int.lt_floor_add_one r]
    have hd : (1 : ℤ) ≤ r.den := by exact_mod_cast r.den_pos
    have B : (0 : ℚ) < ((r.den : ℤ) : ℚ) ^ (n - 1) := by
      have : (0 : ℚ) < ((r.den : ℤ) : ℚ) := by exact_mod_cast r.den_pos
      positivity
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr B) hi
    obtain ⟨z, e⟩ := cleared h hd (by exact_mod_cast (Rat.num_div_den r).symm) ⌊r⌋ k
    have z0 : (0 : ℚ) < z := by rw [← e]; positivity
    have z1 : (z : ℚ) < 1 := by rw [← e]; exact (lt_div_iff₀' B).mp hk
    have : 0 < z := by exact_mod_cast z0
    have : z < 1 := by exact_mod_cast z1
    omega
  -- Step 4
  obtain ⟨z, rfl⟩ := whole
  refine ⟨z, rfl, ?_⟩
  have hZ : z ^ n + ∑ i ∈ range n, c i * z ^ i = 0 := by exact_mod_cast h
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [sum_range_succ'] at hZ
  refine ⟨-(z ^ l + ∑ i ∈ range l, c (i + 1) * z ^ i), ?_⟩
  have : ∑ i ∈ range l, c (i + 1) * z ^ (i + 1) = z * ∑ i ∈ range l, c (i + 1) * z ^ i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [this] at hZ
  linear_combination hZ

/-- The remark: `1/2` is a root of `2X - 1`, and no integer `N ≥ 1` is a common denominator of all
its powers. -/
theorem remark : (2 : ℚ) * (1 / 2) - 1 = 0 ∧
    ∀ N : ℕ, 1 ≤ N → ∃ k : ℕ, ¬ ∃ z : ℤ, (N : ℚ) * (1 / 2) ^ k = z := by
  refine ⟨by norm_num, fun N hN => ⟨N, ?_⟩⟩
  rintro ⟨z, hz⟩
  have lt : (N : ℚ) < 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
  have pos : (0 : ℚ) < N := by exact_mod_cast hN
  have z0 : (0 : ℚ) < z := by rw [← hz]; positivity
  have z1 : (z : ℚ) < 1 := by
    rw [← hz, one_div_pow, mul_one_div, div_lt_one (by positivity)]; exact lt
  have : 0 < z := by exact_mod_cast z0
  have : z < 1 := by exact_mod_cast z1
  omega

end Arche.Lessons.Next.N5Irrational.RationalRoot

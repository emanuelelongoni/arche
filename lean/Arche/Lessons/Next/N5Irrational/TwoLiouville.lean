import Mathlib
import Arche.Lessons.Approximation.Liouville

/-! Liouville numbers, and every real number as a sum of two of them
(`nt.irrational.two-liouville`). -/

namespace Arche.Lessons.Next.N5Irrational.TwoLiouville
open Finset
open scoped Nat

/-- The definition of `nt.irrational.liouville-numbers`. -/
def IsLiouville (x : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ p q : ℤ, 2 ≤ q ∧ 0 < |x - p / q| ∧ |x - p / q| < 1 / (q : ℝ) ^ n

/-- It is the same notion as Mathlib's. -/
lemma isLiouville_iff (x : ℝ) : IsLiouville x ↔ Liouville x := by
  constructor
  · intro h n
    obtain ⟨p, q, hq, h0, h1⟩ := h (n + 1) (by omega)
    refine ⟨p, q, by omega, sub_ne_zero.mp (abs_pos.mp h0), h1.trans_le ?_⟩
    have q1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ q1 (by omega))
  · intro h n _
    obtain ⟨p, q, hq, h0, h1⟩ := h n
    exact ⟨p, q, by omega, abs_pos.mpr (sub_ne_zero.mpr h0), h1⟩

/-- Step 1: a Liouville number is irrational. -/
lemma irrational {x : ℝ} (h : IsLiouville x) : Irrational x := by
  rintro ⟨r, hr⟩
  have b0 : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hx : x = r.num / r.den := by rw [← hr]; exact_mod_cast (Rat.num_div_den r).symm
  -- an exponent with `b ≤ 2^(n-1)`
  obtain ⟨p, q, hq, h0, h1⟩ := h (r.den + 1) (by omega)
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have q0 : (0 : ℝ) < q := by linarith
  have e : x - p / q = ((r.num * q - r.den * p : ℤ) : ℝ) / (r.den * q) := by
    rw [hx, div_sub_div _ _ b0.ne' q0.ne']; push_cast; rfl
  have num : r.num * q - r.den * p ≠ 0 := by
    intro z; rw [e, z] at h0; simp at h0
  have low : 1 / ((r.den : ℝ) * q) ≤ |x - p / q| := by
    rw [e, abs_div, abs_of_pos (mul_pos b0 q0)]
    gcongr
    exact_mod_cast Int.one_le_abs num
  have lt := (one_div_lt_one_div (mul_pos b0 q0) (by positivity)).mp (low.trans_lt h1)
  rw [pow_succ] at lt
  have lt' : (q : ℝ) ^ r.den < r.den := lt_of_mul_lt_mul_right lt q0.le
  have : (r.den : ℝ) < 2 ^ r.den := by exact_mod_cast Nat.lt_two_pow_self
  linarith [pow_le_pow_left₀ (by norm_num) q2 r.den]

/-- Step 2: a Liouville number is transcendental, by Liouville's inequality. -/
lemma transcendental {x : ℝ} (h : IsLiouville x) : Transcendental ℤ x := by
  intro alg
  have hQ : IsAlgebraic ℚ x := alg.extendScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)
  have hd : 2 ≤ (minpoly ℚ x).natDegree := by
    have pos := minpoly.natDegree_pos hQ.isIntegral
    have ne : (minpoly ℚ x).natDegree ≠ 1 := fun e => by
      obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.mp e
      exact irrational h ⟨r, hr⟩
    omega
  obtain ⟨c, hc, low⟩ := Arche.Lessons.Approximation.Liouville.algebraicBound hQ hd
  set d := (minpoly ℚ x).natDegree
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / c) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨p, q, hq, -, h1⟩ := h (d + k) (by omega)
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have q0 : (0 : ℝ) < q := by linarith
  have lt := (low p q (by omega)).trans_lt h1
  rw [div_lt_div_iff₀ (by positivity) (by positivity), pow_add, one_mul] at lt
  have : c * (q : ℝ) ^ k < 1 := by
    by_contra! g
    have := mul_le_mul_of_nonneg_left g (show (0 : ℝ) ≤ (q : ℝ) ^ d by positivity)
    linarith
  have a := (div_lt_iff₀' hc).mp hk
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) q2 k) hc.le
  linarith

/-- Step 3: `r x + s` is a Liouville number for rational `r ≠ 0` and `s`. -/
lemma affine {x : ℝ} (h : IsLiouville x) (r s : ℚ) (hr : r ≠ 0) : IsLiouville (r * x + s) := by
  intro m hm
  -- a common denominator
  obtain ⟨u, w, t, ht, er, es⟩ : ∃ u w t : ℤ, 1 ≤ t ∧ (r : ℝ) = u / t ∧ (s : ℝ) = w / t := by
    refine ⟨r.num * s.den, s.num * r.den, r.den * s.den, ?_, ?_, ?_⟩
    · exact_mod_cast Nat.mul_pos r.den_pos s.den_pos
    · have : (s.den : ℝ) ≠ 0 := by exact_mod_cast s.den_ne_zero
      push_cast; rw [mul_div_mul_right _ _ this]; exact_mod_cast (Rat.num_div_den r).symm
    · have : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
      push_cast
      rw [mul_comm (r.den : ℝ), mul_div_mul_right _ _ this]
      exact_mod_cast (Rat.num_div_den s).symm
  have t1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have t0 : (0 : ℝ) < t := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (|(r : ℝ)| * t ^ m) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨p, q, hq, h0, h1⟩ := h (k + m) (by omega)
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have q0 : (0 : ℝ) < q := by linarith
  have r0 : 0 < |(r : ℝ)| := abs_pos.mpr (by exact_mod_cast hr)
  have e : (r : ℝ) * x + s - ((u * p + w * q : ℤ) : ℝ) / ((t * q : ℤ) : ℝ) = r * (x - p / q) := by
    rw [er, es]; push_cast; field_simp; ring
  refine ⟨u * p + w * q, t * q, by nlinarith, ?_, ?_⟩
  · rw [e, abs_mul]; exact mul_pos r0 h0
  · rw [e, abs_mul]
    refine (mul_lt_mul_of_pos_left h1 r0).trans_le ?_
    have := hk.le.trans (pow_le_pow_left₀ (by norm_num) q2 k)
    push_cast
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), mul_pow, pow_add, ← mul_assoc,
      one_mul]
    exact mul_le_mul_of_nonneg_right this (by positivity)

/-! ### Step 4: decimals with long rows of zeros

`e : ℕ → Fin 10` gives the digits, and `Real.ofDigits e = ∑ e i · 10^(-(i+1))`; so the index `i`
belongs to the place `k = i + 1`. The places `k` with `n! ≤ k < (n+1)!` form the block `n`. -/

private lemma cut (e : ℕ → Fin 10) (N : ℕ) :
    ∃ p : ℤ, ∑ i ∈ range N, Real.ofDigitsTerm e i = p / (10 : ℝ) ^ N := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨10 * p + (e N : ℕ), ?_⟩
    rw [sum_range_succ, hp, Real.ofDigitsTerm]
    push_cast
    rw [pow_succ]; field_simp

/-- If the digits in the block `n` are `0`, then the number is close to a fraction. -/
lemma block (e : ℕ → Fin 10) {n : ℕ} (hn : 2 ≤ n)
    (hz : ∀ i, n ! ≤ i + 1 → i + 1 < (n + 1)! → e i = 0) :
    ∃ p q : ℤ, 2 ≤ q ∧ 0 ≤ Real.ofDigits e - p / q ∧
      Real.ofDigits e - p / q < 1 / (q : ℝ) ^ n := by
  have f2 : 2 ≤ n ! := hn.trans (Nat.self_le_factorial n)
  have fs : (n + 1)! = n * n ! + n ! := by rw [Nat.factorial_succ]; ring
  have hle : n.factorial - 1 ≤ (n + 1)! - 1 := by have := Nat.zero_le (n * n !); omega
  obtain ⟨p, hp⟩ := cut e (n.factorial - 1)
  refine ⟨p, 10 ^ (n.factorial - 1), ?_, ?_⟩
  · have : (10 : ℤ) ^ 1 ≤ 10 ^ (n.factorial - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  -- the sum up to the block and the sum up to its end agree
  have same : ∑ i ∈ range ((n + 1)! - 1), Real.ofDigitsTerm e i = p / (10 : ℝ) ^ (n.factorial - 1) := by
    rw [← hp]
    symm
    refine sum_subset (range_mono hle) fun i hi hi' => ?_
    simp only [mem_range] at hi hi'
    simp [Real.ofDigitsTerm, hz i (by omega) (by omega)]
  have split := Real.ofDigits_eq_sum_add_ofDigits e ((n + 1)! - 1)
  rw [same] at split
  set rest := Real.ofDigits fun i => e (i + ((n + 1)! - 1))
  have r0 : 0 ≤ rest := Real.ofDigits_nonneg _
  have r1 : rest ≤ 1 := Real.ofDigits_le_one _
  have diff : Real.ofDigits e - (p : ℝ) / ((10 ^ (n.factorial - 1) : ℤ) : ℝ)
      = ((10 : ℝ) ^ ((n + 1)! - 1))⁻¹ * rest := by
    rw [split]; push_cast; ring
  rw [diff]
  refine ⟨by positivity, ?_⟩
  -- `(n+1)! - 1 - n (n! - 1) = n! + n - 1 > 0`
  have ex : (n.factorial - 1) * n < (n + 1)! - 1 := by
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n.factorial by omega)
    rw [fs, hf]
    have : n * (f + 1) = f * n + n := by ring
    simp only [Nat.add_sub_cancel]; omega
  calc ((10 : ℝ) ^ ((n + 1)! - 1))⁻¹ * rest ≤ ((10 : ℝ) ^ ((n + 1)! - 1))⁻¹ :=
        mul_le_of_le_one_right (by positivity) r1
    _ < ((10 : ℝ) ^ ((n.factorial - 1) * n))⁻¹ := by gcongr; norm_num
    _ = 1 / (((10 ^ (n.factorial - 1) : ℤ) : ℝ)) ^ n := by push_cast; rw [pow_mul, one_div]

/-- If there are such blocks beyond every bound, then the number is rational or Liouville. -/
lemma dichotomy (e : ℕ → Fin 10)
    (hz : ∀ m, ∃ n, m ≤ n ∧ 2 ≤ n ∧ ∀ i, n ! ≤ i + 1 → i + 1 < (n + 1)! → e i = 0) :
    (∃ r : ℚ, Real.ofDigits e = r) ∨ IsLiouville (Real.ofDigits e) := by
  by_cases hr : ∃ r : ℚ, Real.ofDigits e = r
  · exact Or.inl hr
  refine Or.inr fun m _ => ?_
  obtain ⟨n, hmn, hn, hb⟩ := hz m
  obtain ⟨p, q, hq, h0, h1⟩ := block e hn hb
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have ne : Real.ofDigits e - p / q ≠ 0 := fun z =>
    hr ⟨(p : ℚ) / q, by push_cast; linarith⟩
  refine ⟨p, q, hq, abs_pos.mpr ne, ?_⟩
  rw [abs_of_nonneg h0]
  exact h1.trans_le (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ q1 hmn))

/-- The place `k` lies in a block with an odd number. -/
def OddBlock (k : ℕ) : Prop := ∃ n, Odd n ∧ n ! ≤ k ∧ k < (n + 1)!

private lemma block_unique {k n n' : ℕ} (h1 : n ! ≤ k) (h2 : k < (n + 1)!) (h1' : n' ! ≤ k)
    (h2' : k < (n' + 1)!) : n = n' := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := Nat.factorial_le (show n + 1 ≤ n' by omega); omega
  · have := Nat.factorial_le (show n' + 1 ≤ n by omega); omega

open Classical in
/-- Step 4: a number `y = ∑ d_k 10^(-k)` is a sum of two numbers, each rational or Liouville. -/
lemma deal (d : ℕ → Fin 10) : ∃ u v : ℝ, Real.ofDigits d = u + v ∧
    ((∃ r : ℚ, u = r) ∨ IsLiouville u) ∧ ((∃ r : ℚ, v = r) ∨ IsLiouville v) := by
  let a : ℕ → Fin 10 := fun i => if OddBlock (i + 1) then d i else 0
  let b : ℕ → Fin 10 := fun i => if OddBlock (i + 1) then 0 else d i
  refine ⟨Real.ofDigits a, Real.ofDigits b, ?_, dichotomy a fun m => ?_, dichotomy b fun m => ?_⟩
  · unfold Real.ofDigits
    rw [← Real.summable_ofDigitsTerm.tsum_add Real.summable_ofDigitsTerm]
    refine tsum_congr fun i => ?_
    by_cases h : OddBlock (i + 1) <;> simp [Real.ofDigitsTerm, a, b, h]
  · refine ⟨2 * m + 2, by omega, by omega, fun i h1 h2 => ?_⟩
    refine ite_eq_right ?_
    rintro ⟨n', ho, h1', h2'⟩
    have := block_unique h1 h2 h1' h2'
    obtain ⟨t, ht⟩ := ho; omega
  · refine ⟨2 * m + 3, by omega, by omega, fun i h1 h2 => ?_⟩
    exact ite_eq_left ⟨2 * m + 3, ⟨m + 1, by ring⟩, h1, h2⟩

/-- Every place belongs to a block, so `v` above is the sum over the blocks with even number. -/
lemma block_exists {k : ℕ} (hk : 1 ≤ k) : ∃ n, 1 ≤ n ∧ n ! ≤ k ∧ k < (n + 1)! := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨1, by decide⟩
  | succ k hk ih =>
    obtain ⟨n, h1, h2, h3⟩ := ih
    rcases Nat.lt_or_ge (k + 1) (n + 1)! with h | h
    · exact ⟨n, h1, by omega, h⟩
    · refine ⟨n + 1, by omega, h, ?_⟩
      have := (Nat.factorial_lt (show 0 < n + 1 by omega)).mpr (show n + 1 < n + 1 + 1 by omega)
      omega

/-- The number `L = ∑_{k ≥ 1} 10^(-k!)` is a Liouville number. -/
lemma liouville_L : IsLiouville (∑' k : ℕ, 1 / (10 : ℝ) ^ (k + 1)!) := by
  have h := affine ((isLiouville_iff _).mpr
    (liouville_liouvilleNumber (m := 10) (by norm_num))) 1 (-(1 / 10)) one_ne_zero
  have e := (LiouvilleNumber.summable (m := 10) (by norm_num)).tsum_eq_zero_add
  convert h using 1
  unfold liouvilleNumber
  push_cast
  rw [e]
  norm_num

/-- Step 5: every real number is the sum of two Liouville numbers. -/
lemma sum_of_two (x : ℝ) : ∃ u v : ℝ, IsLiouville u ∧ IsLiouville v ∧ x = u + v := by
  have shift {y : ℝ} (h : IsLiouville y) (s : ℚ) : IsLiouville (s + y) := by
    simpa [add_comm] using affine h 1 s one_ne_zero
  have half (h : IsLiouville x) : ∃ u v : ℝ, IsLiouville u ∧ IsLiouville v ∧ x = u + v := by
    have := affine h (1 / 2) 0 (by norm_num)
    exact ⟨_, _, this, this, by push_cast; ring⟩
  have dig : Real.ofDigits (Real.digits (Int.fract x) 10) = Int.fract x :=
    Real.ofDigits_digits (by norm_num) ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
  obtain ⟨u, v, e, hu, hv⟩ := deal (Real.digits (Int.fract x) 10)
  have ex : x = ⌊x⌋ + u + v := by rw [add_assoc, ← e, dig, Int.floor_add_fract]
  rcases hu with ⟨r, rfl⟩ | hu <;> rcases hv with ⟨r', rfl⟩ | hv
  · -- both rational: `x = L + (x - L)`
    refine ⟨_, _, liouville_L, ?_, (add_sub_cancel _ x).symm⟩
    have := affine liouville_L (-1) (⌊x⌋ + r + r') (by norm_num)
    convert this using 1
    push_cast; linarith
  · refine half ?_
    rw [ex]; simpa using shift hv (⌊x⌋ + r)
  · refine half ?_
    have := shift hu (⌊x⌋ + r')
    rw [ex]; convert this using 1; push_cast; ring
  · exact ⟨⌊x⌋ + u, v, by simpa using shift hu ⌊x⌋, hv, ex⟩

/-- `nt.irrational.two-liouville.proof`. (a) Liouville numbers are transcendental. (b) The image
`r x + s` with rational `r ≠ 0`, `s` is a Liouville number again. (c) Every real number is the sum
of two Liouville numbers. -/
theorem twoLiouville :
    (∀ x : ℝ, IsLiouville x → Transcendental ℤ x) ∧
    (∀ x : ℝ, IsLiouville x → ∀ r s : ℚ, r ≠ 0 → IsLiouville (r * x + s)) ∧
    ∀ x : ℝ, ∃ u v : ℝ, IsLiouville u ∧ IsLiouville v ∧ x = u + v :=
  ⟨fun _ => transcendental, fun _ => affine, sum_of_two⟩

end Arche.Lessons.Next.N5Irrational.TwoLiouville

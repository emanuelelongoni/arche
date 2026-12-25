import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.OverTheEdge.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.series.blocks.over-the-edge`, stated in the section
"Blocks".
-/

open Finset

/-- The partial sum `1 + 1/2 + … + 1/n`. -/
noncomputable def H (n : ℕ) : ℝ := ∑ i ∈ Icc 1 n, 1 / (i : ℝ)

theorem H_succ (n : ℕ) : H (n + 1) = H n + 1 / ((n + 1 : ℕ) : ℝ) :=
  sum_Icc_succ_top (by omega) _

theorem H_mono : Monotone H := monotone_nat_of_le_succ fun n => by
  rw [H_succ]
  have : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  linarith

/-- Mathlib's harmonic numbers, which are rational, are the same numbers. -/
theorem H_eq (n : ℕ) : H n = (harmonic n : ℝ) := by
  rw [harmonic_eq_sum_Icc, H]
  push_cast
  exact sum_congr rfl fun i _ => one_div _

/-- A sum up to `k` is one up to `m` and the block after it. -/
theorem H_block {m k : ℕ} (h : m ≤ k) : H k = H m + ∑ i ∈ Ioc m k, 1 / (i : ℝ) := by
  induction k, h using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [H_succ, ih, sum_Ioc_succ_top (by omega)]; ring

/-- The block that ends with `1/2^(k+1)` is worth at least `1/2`. -/
theorem lower (k : ℕ) : 1 / 2 ≤ ∑ i ∈ Ioc (2 ^ k : ℕ) (2 ^ (k + 1)), 1 / (i : ℝ) := by
  have h : ∀ i ∈ Ioc (2 ^ k : ℕ) (2 ^ (k + 1)), 1 / (2 : ℝ) ^ (k + 1) ≤ 1 / (i : ℝ) := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_Ioc.1 hi
    have : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    exact one_div_le_one_div_of_le this (by exact_mod_cast h2)
  have := card_nsmul_le_sum _ _ _ h
  rw [Nat.card_Ioc, show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ]; omega, nsmul_eq_mul] at this
  refine le_trans (le_of_eq ?_) this
  push_cast
  rw [pow_succ]
  field_simp

/-- The block from `1/2^k` to `1/(2^(k+1) - 1)` is worth at most 1. -/
theorem upper (k : ℕ) : ∑ i ∈ Ioc (2 ^ k - 1 : ℕ) (2 ^ (k + 1) - 1), 1 / (i : ℝ) ≤ 1 := by
  have pos : 0 < (2 : ℕ) ^ k := by positivity
  have h : ∀ i ∈ Ioc (2 ^ k - 1 : ℕ) (2 ^ (k + 1) - 1), 1 / (i : ℝ) ≤ 1 / (2 : ℝ) ^ k := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_Ioc.1 hi
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 2 ^ k ≤ i))
  have := sum_le_card_nsmul _ _ _ h
  rw [Nat.card_Ioc, show 2 ^ (k + 1) - 1 - (2 ^ k - 1) = 2 ^ k by rw [pow_succ]; omega,
    nsmul_eq_mul] at this
  refine this.trans (le_of_eq ?_)
  push_cast
  field_simp

/-- A bound for a logarithm, from `e > 2.718`. -/
theorem log_lt {x : ℝ} (m n : ℕ) (hx : 0 < x) (h : x ^ m < 2.718 ^ n) : m * Real.log x < n := by
  have e1 : (2.718 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have e2 : (2.718 : ℝ) ^ n ≤ Real.exp n := by
    have := pow_le_pow_left₀ (by norm_num) e1 n
    rwa [← Real.exp_natCast_mul, mul_one] at this
  have e3 := Real.log_lt_log (pow_pos hx m) (h.trans_le e2)
  rwa [Real.log_exp, Real.log_pow] at e3

/-- The claim `m3`. -/
theorem certificate :
    -- after `2^k` terms the sum is at least `1 + k/2`
    (∀ k : ℕ, 1 + (k : ℝ) / 2 ≤ H (2 ^ k)) ∧
    -- after `2^k - 1` terms it is at most `k`
    (∀ k : ℕ, H (2 ^ k - 1) ≤ k) ∧
    -- the blocks behind the two: at least `1/2`, and at most 1
    (∀ k : ℕ, 1 / 2 ≤ ∑ i ∈ Ioc (2 ^ k : ℕ) (2 ^ (k + 1)), 1 / (i : ℝ)) ∧
    (∀ k : ℕ, ∑ i ∈ Ioc (2 ^ k - 1 : ℕ) (2 ^ (k + 1) - 1), 1 / (i : ℝ) ≤ 1) ∧
    -- the least numbers of books for more than 1, 2 and 3 lengths
    IsLeast {n : ℕ | 1 < 1 / 2 * H n} 4 ∧
    IsLeast {n : ℕ | 2 < 1 / 2 * H n} 31 ∧
    IsLeast {n : ℕ | 3 < 1 / 2 * H n} 227 ∧
    -- ten lengths take more than 260 million books
    (∀ n : ℕ, 10 ≤ 1 / 2 * H n → 260000000 < n) := by
  have least : ∀ (c : ℚ) (m : ℕ), harmonic m ≤ 2 * c → 2 * c < harmonic (m + 1) →
      IsLeast {n : ℕ | (c : ℝ) < 1 / 2 * H n} (m + 1) := by
    intro c m h1 h2
    have h1' : H m ≤ 2 * c := by rw [H_eq]; exact_mod_cast h1
    have h2' : 2 * c < H (m + 1) := by rw [H_eq]; exact_mod_cast h2
    constructor
    · change (c : ℝ) < 1 / 2 * H (m + 1)
      linarith
    · intro n hn
      change (c : ℝ) < 1 / 2 * H n at hn
      by_contra hc
      have := H_mono (by omega : n ≤ m)
      linarith
  refine ⟨?_, ?_, lower, upper, ?_, ?_, ?_, ?_⟩
  · intro k
    induction k with
    | zero => simp [H]
    | succ k ih =>
      rw [H_block (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))]
      push_cast
      linarith [lower k]
  · intro k
    induction k with
    | zero => simp [H]
    | succ k ih =>
      rw [H_block (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)) 1)]
      push_cast
      linarith [upper k]
  · exact_mod_cast least 1 3 (by norm_num [harmonic, sum_range_succ])
      (by norm_num [harmonic, sum_range_succ])
  · exact_mod_cast least 2 30 (by norm_num [harmonic, sum_range_succ])
      (by norm_num [harmonic, sum_range_succ])
  · exact_mod_cast least 3 226 (by norm_num [harmonic, sum_range_succ])
      (by norm_num [harmonic, sum_range_succ])
  · intro n hn
    by_contra hc
    have h1 := H_mono (not_lt.1 hc)
    -- `H n - log n` falls
    have h2 := Real.strictAnti_eulerMascheroniSeq' (by norm_num : 20 < 260000000)
    simp only [Real.eulerMascheroniSeq', ← H_eq] at h2
    norm_num only [ite_false] at h2
    have h20 : H 20 < 3.5978 := by
      rw [H_eq]
      have : harmonic 20 < 35978 / 10000 := by norm_num [harmonic, sum_range_succ]
      have : (harmonic 20 : ℝ) < ((35978 / 10000 : ℚ) : ℝ) := by exact_mod_cast this
      norm_num at this ⊢
    have e : Real.log 260000000 = Real.log 20 + Real.log 13000000 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have l := log_lt (x := 13000000) 5 82 (by norm_num) (by norm_num)
    norm_num at h2 h20 l
    linarith

end Arche.Developments.OverTheEdge.Claim3

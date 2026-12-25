import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TheGenerousBank.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.series.e.the-generous-bank`, stated in the section
"The interest and its interest".
-/

open Filter Topology Finset

/-- What one coin becomes if the interest of a hundred per cent is paid in `n` equal parts. -/
noncomputable def x (n : ℕ) : ℝ := (1 + 1 / (n : ℝ)) ^ n

/-- The heap number `k`: one part `1/n · … · 1/n` for each choice of `k` of the `n` payments. -/
noncomputable def heap (n k : ℕ) : ℝ := n.choose k * (1 / (n : ℝ) ^ k)

/-- The partial sum `1 + 1/1! + … + 1/m!`. -/
noncomputable def s (m : ℕ) : ℝ := ∑ k ∈ range (m + 1), 1 / (k.factorial : ℝ)

theorem x_eq (n : ℕ) : x n = ∑ k ∈ range (n + 1), heap n k := by
  rw [x, add_comm, add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [heap, one_pow, mul_one, div_pow, one_pow, mul_comm]

theorem heap_eq {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    heap n k = 1 / k.factorial * ∏ i ∈ range k, (1 - (i : ℝ) / n) := by
  have pn : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have h : ∏ i ∈ range k, (1 - (i : ℝ) / n) = (n.descFactorial k : ℝ) / n ^ k := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
      show (n : ℝ) ^ k = ∏ _i ∈ range k, (n : ℝ) by simp, ← prod_div_distrib]
    refine prod_congr rfl fun i hi => ?_
    rw [Nat.cast_sub (by have := mem_range.1 hi; omega)]
    field_simp
  have pk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  rw [h, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, heap]
  field_simp

theorem heap_nonneg (n k : ℕ) : 0 ≤ heap n k := by unfold heap; positivity

theorem heap_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) : heap n k ≤ 1 / k.factorial := by
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  rw [heap_eq hn hk]
  refine mul_le_of_le_one_right (by positivity) (prod_le_one₀ (fun i hi => ?_) fun i _ => ?_)
  · have : (i : ℝ) ≤ n := by exact_mod_cast (mem_range.1 hi).le.trans hk
    exact sub_nonneg.2 ((div_le_one pn).2 this)
  · exact sub_le_self _ (by positivity)

theorem heap_tendsto (k : ℕ) :
    Tendsto (fun n => heap n k) atTop (𝓝 (1 / (k.factorial : ℝ))) := by
  have p := tendsto_finsetProd (range k) fun i _ =>
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ))
  have q := p.const_mul (1 / (k.factorial : ℝ))
  simp only [sub_zero, prod_const_one, mul_one] at q
  refine q.congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop k] with n h1 h2
  exact (heap_eq h1 h2).symm

theorem two_pow_le (k : ℕ) : 2 ^ k ≤ (k + 1).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

theorem s_le (m : ℕ) : s m ≤ 3 - 2 * (1 / 2) ^ m := by
  induction m with
  | zero => norm_num [s]
  | succ m ih =>
    have h : 1 / ((m + 1).factorial : ℝ) ≤ (1 / 2) ^ m := by
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast two_pow_le m)
    rw [s, sum_range_succ, ← s, pow_succ]
    linarith

theorem s_lt (m : ℕ) : s m < 3 := by
  have : (0 : ℝ) < (1 / 2) ^ m := by positivity
  linarith [s_le m]

/-- The claim `m2`. -/
theorem certificate :
    -- the money, sorted into heaps
    (∀ n : ℕ, 1 ≤ n → x n = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (1 / (n : ℝ) ^ k)) ∧
    -- the size of a heap: `1/k!` times the factors `1 - i/n` for `i` from 1 to `k - 1`
    (∀ n k : ℕ, 1 ≤ k → k ≤ n → (n.choose k : ℝ) * (1 / (n : ℝ) ^ k) =
      1 / k.factorial * ∏ i ∈ Ico 1 k, (1 - (i : ℝ) / n)) ∧
    -- it is never negative, never more than `1/k!`, and goes to `1/k!` if `k` stays the same
    (∀ n k : ℕ, 1 ≤ n → k ≤ n → 0 ≤ (n.choose k : ℝ) * (1 / (n : ℝ) ^ k) ∧
      (n.choose k : ℝ) * (1 / (n : ℝ) ^ k) ≤ 1 / k.factorial) ∧
    (∀ k : ℕ, Tendsto (fun n : ℕ => (n.choose k : ℝ) * (1 / (n : ℝ) ^ k)) atTop
      (𝓝 (1 / (k.factorial : ℝ)))) ∧
    -- so `x n` is at most `s n`, and every `s m` is below 3 because `k!` is at least `2^(k - 1)`
    (∀ n : ℕ, 1 ≤ n → x n ≤ s n) ∧ (∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ k.factorial) ∧
    (∀ m : ℕ, s m < 3) ∧
    -- the first `m + 1` heaps together go to `s m`, and are at most `x n`
    (∀ m : ℕ, Tendsto (fun n : ℕ => ∑ k ∈ range (m + 1), (n.choose k : ℝ) * (1 / (n : ℝ) ^ k))
      atTop (𝓝 (s m))) ∧
    (∀ m n : ℕ, 1 ≤ n → m ≤ n →
      ∑ k ∈ range (m + 1), (n.choose k : ℝ) * (1 / (n : ℝ) ^ k) ≤ x n) := by
  refine ⟨fun n _ => x_eq n, fun n k hk hn => ?_, fun n k hn hk => ⟨heap_nonneg n k, heap_le hn hk⟩,
    heap_tendsto, fun n hn => ?_, fun k hk => ?_, s_lt,
    fun m => tendsto_finsetSum _ fun k _ => heap_tendsto k, fun m n _ h => ?_⟩
  · refine (heap_eq (hk.trans hn) hn).trans ?_
    rw [range_eq_Ico, prod_eq_prod_Ico_succ_bot (by omega)]
    simp
  · rw [x_eq]
    exact sum_le_sum fun k hk => heap_le hn (Nat.le_of_lt_succ (mem_range.1 hk))
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact two_pow_le j
  · rw [x_eq]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => heap_nonneg n k

end Arche.Developments.TheGenerousBank.Claim2

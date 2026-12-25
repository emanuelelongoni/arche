import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.TheGenerousBank.Claim3

/-!
Certificate for the claim `m3` of `dev.ana.series.e.the-generous-bank`, stated in the section
"The interest and its interest" and in the box "The same number". That `x n` has a limit is not
assumed: it comes out of the two halves "not more" and "not less", without the inequality of the
means.
-/

open Filter Topology Finset

/-- What one coin becomes if the interest of a hundred per cent is paid in `n` equal parts. -/
noncomputable def x (n : ℕ) : ℝ := (1 + 1 / (n : ℝ)) ^ n

/-- The heap number `k`. -/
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

theorem s_mono : Monotone s :=
  monotone_nat_of_le_succ fun m => by
    rw [s, s, sum_range_succ _ (m + 1)]
    exact le_add_of_nonneg_right (by positivity)

/-- The sum of all `1/k!` has a value, because its partial sums rise and stay below 3. -/
theorem has_value : Summable fun k : ℕ => 1 / (k.factorial : ℝ) :=
  summable_of_sum_range_le (c := 3) (fun k => by positivity) fun m =>
    (sum_le_sum_of_subset_of_nonneg (range_mono m.le_succ) fun k _ _ => by positivity).trans
      (s_lt m).le

/-- Not more. -/
theorem not_more {n : ℕ} (hn : 1 ≤ n) : x n ≤ ∑' k : ℕ, 1 / (k.factorial : ℝ) := by
  rw [x_eq]
  exact (sum_le_sum fun k hk => heap_le hn (Nat.le_of_lt_succ (mem_range.1 hk))).trans
    (has_value.sum_le_tsum _ fun k _ => by positivity)

/-- Not less: whatever number below `s m` is given, sooner or later `x n` is larger. -/
theorem not_less (m : ℕ) {c : ℝ} (hc : c < s m) : ∀ᶠ n in atTop, c < x n := by
  have h : Tendsto (fun n => ∑ k ∈ range (m + 1), heap n k) atTop (𝓝 (s m)) :=
    tendsto_finsetSum _ fun k _ => heap_tendsto k
  filter_upwards [h.eventually_const_lt hc, eventually_ge_atTop m] with n h1 h2
  refine h1.trans_le ?_
  rw [x_eq]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => heap_nonneg n k

theorem s_tendsto : Tendsto s atTop (𝓝 (∑' k : ℕ, 1 / (k.factorial : ℝ))) :=
  (tendsto_add_atTop_iff_nat 1).2 has_value.hasSum.tendsto_sum_nat

theorem x_tendsto : Tendsto x atTop (𝓝 (∑' k : ℕ, 1 / (k.factorial : ℝ))) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨m, hm⟩ := (s_tendsto.eventually_const_lt hc).exists
    exact not_less m hm
  · exact (eventually_ge_atTop 1).mono fun n hn => (not_more hn).trans_lt hc

theorem value_eq : ∑' k : ℕ, 1 / (k.factorial : ℝ) = Real.exp 1 := by
  have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  simp only [one_pow, ← Real.exp_eq_exp_ℝ] at h
  exact h.tsum_eq

/-- The claim `m3`. -/
theorem certificate :
    -- the sum of all `1/k!` has a value, and it is at most 3
    (Summable fun k : ℕ => 1 / (k.factorial : ℝ)) ∧
    (∀ m : ℕ, s m ≤ ∑' k : ℕ, 1 / (k.factorial : ℝ)) ∧
    ∑' k : ℕ, 1 / (k.factorial : ℝ) ≤ 3 ∧
    -- not more
    (∀ n : ℕ, 1 ≤ n → x n ≤ s n ∧ x n ≤ ∑' k : ℕ, 1 / (k.factorial : ℝ)) ∧
    -- not less
    (∀ (m : ℕ) (c : ℝ), c < s m → ∃ N : ℕ, ∀ n ≥ N, c < x n) ∧
    -- so the limit of `(1 + 1/n)^n` is the value of the sum
    Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ n) atTop
      (𝓝 (∑' k : ℕ, 1 / (k.factorial : ℝ))) ∧
    -- and both are `e`
    ∑' k : ℕ, 1 / (k.factorial : ℝ) = Real.exp 1 ∧
    Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp 1)) := by
  refine ⟨has_value, fun m => has_value.sum_le_tsum _ fun k _ => by positivity,
    le_of_tendsto' s_tendsto fun m => (s_lt m).le, fun n hn => ⟨?_, not_more hn⟩,
    fun m c hc => eventually_atTop.1 (not_less m hc), x_tendsto, value_eq, ?_⟩
  · rw [x_eq]
    exact sum_le_sum fun k hk => heap_le hn (Nat.le_of_lt_succ (mem_range.1 hk))
  · rw [← value_eq]
    exact x_tendsto

end Arche.Developments.TheGenerousBank.Claim3

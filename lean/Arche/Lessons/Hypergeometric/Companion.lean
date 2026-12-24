import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic
import Arche.Lessons.Hypergeometric.WZ

namespace Arche.Lessons.Hypergeometric.Companion
open Finset Filter Topology
noncomputable section

/-- `C(n, k-1)`, which is 0 for `k = 0`. -/
def prev (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => n.choose k

def F (n k : ℕ) : ℝ := (n.choose k : ℝ) ^ 2 / (2 * n).choose n

def G (n k : ℕ) : ℝ :=
  -((3 * n + 3 - 2 * k) / (2 * (2 * n + 1))) * ((prev n k : ℝ) ^ 2 / (2 * n).choose n)

lemma central_pos (n : ℕ) : (0 : ℝ) < (2 * n).choose n := by
  exact_mod_cast Nat.choose_pos (by omega)

/-- `C(2n+2,n+1) = 2(2n+1)/(n+1) C(2n,n)`, cleared of the denominator. -/
lemma central_step (n : ℕ) :
    ((n : ℝ) + 1) * (2 * (n + 1)).choose (n + 1) = 2 * (2 * n + 1) * (2 * n).choose n := by
  have := Nat.succ_mul_centralBinom_succ n
  simp only [Nat.centralBinom] at this
  exact_mod_cast this

/-- Pascal's rule `C(n+1,k) = u + v`. -/
lemma pascal (n k : ℕ) : ((n + 1).choose k : ℝ) = n.choose k + prev n k := by
  rcases k with _ | k
  · simp [prev]
  · rw [Nat.choose_succ_succ]; simp [prev, add_comm]

/-- `(n+1-k) v = k u`, also for `k = 0` and for `k > n`. -/
lemma neighbours (n k : ℕ) : ((n : ℝ) + 1 - k) * prev n k = k * n.choose k := by
  rcases k with _ | k
  · simp [prev]
  · have := Nat.choose_succ_right_eq n k
    rcases le_or_gt k n with h | h
    · have h2 : (n.choose (k + 1) : ℝ) * (k + 1) = n.choose k * (n - k) := by
        rw [← Nat.cast_sub h]; exact_mod_cast this
      simp only [prev]; push_cast; linarith
    · simp [prev, Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n < k + 1 by omega)]

/-- Step 1. -/
theorem pair (n k : ℕ) : F (n + 1) k - F n k = G n (k + 1) - G n k := by
  set u : ℝ := (n.choose k : ℝ) with hu
  set v : ℝ := (prev n k : ℝ) with hv
  set c : ℝ := ((2 * n).choose n : ℝ) with hcc
  have hc : 0 < c := central_pos n
  have hd : (0 : ℝ) < (2 * (n + 1)).choose (n + 1) := central_pos (n + 1)
  have key : ((n : ℝ) + 1 - k) * v = k * u := neighbours n k
  -- the equation after multiplication by `2(2n+1) c`
  have poly : ((n : ℝ) + 1) * (u + v) ^ 2 - 2 * (2 * n + 1) * u ^ 2 =
      -(3 * n + 1 - 2 * k) * u ^ 2 + (3 * n + 3 - 2 * k) * v ^ 2 := by
    have e : ((n : ℝ) + 1 - k) * v ^ 2 = k * u * v := by rw [← key]; ring
    linear_combination (-2) * e + 2 * u * key
  have first : F (n + 1) k = (n + 1) * (u + v) ^ 2 / (2 * (2 * n + 1) * c) := by
    rw [F, pascal, ← central_step, mul_div_mul_left _ _ (by positivity)]
  have hn : (0 : ℝ) < 2 * n + 1 := by positivity
  rw [first]
  simp only [F, G]
  rw [show ((prev n (k + 1) : ℕ) : ℝ) = u from rfl]
  change _ - u ^ 2 / c = _ * (u ^ 2 / c) - _ * (v ^ 2 / c)
  push_cast
  field_simp
  linear_combination poly

lemma G_zero (n : ℕ) : G n 0 = 0 := by simp [G, prev]

lemma G_edge (n : ℕ) : Tendsto (G n) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (n + 1)] with k hk
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp [G, prev, Nat.choose_eq_zero_of_lt (show n < k by omega)]

lemma partial_sum {n L : ℕ} (h : n + 1 ≤ L) :
    ∑ k ∈ range L, F n k = (∑ k ∈ range (n + 1), (n.choose k : ℝ) ^ 2) / (2 * n).choose n := by
  rw [sum_div]
  symm
  refine sum_subset (by simpa using h) fun k _ hk => ?_
  simp only [mem_range, not_lt] at hk
  rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Step 2. The sum does not depend on `n`, and it is 1 for `n = 0`. -/
theorem squares (n : ℕ) : ∑ k ∈ range (n + 1), n.choose k ^ 2 = (2 * n).choose n := by
  have start : Tendsto (fun L => ∑ k ∈ range L, F 0 k) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    rw [partial_sum (by omega)]; simp
  have lim := WZ.constant pair G_zero G_edge start n
  have lim2 : Tendsto (fun L => ∑ k ∈ range L, F n k) atTop
      (𝓝 ((∑ k ∈ range (n + 1), (n.choose k : ℝ) ^ 2) / (2 * n).choose n)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (n + 1)] with L hL
    rw [partial_sum hL]
  have := tendsto_nhds_unique lim2 lim
  rw [div_eq_one_iff_eq (central_pos n).ne'] at this
  exact_mod_cast this

lemma two_pow_le (n : ℕ) : (2 : ℝ) ^ n ≤ (2 * n).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := central_step n
    have hp : (0 : ℝ) ≤ 2 ^ n := by positivity
    have : ((n : ℝ) + 1) * 2 ^ (n + 1) ≤ (n + 1) * (2 * (n + 1)).choose (n + 1) := by
      rw [h, pow_succ]
      have hn : (0 : ℝ) ≤ n := by positivity
      nlinarith [mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 2 * (2 * n + 1) by positivity),
        mul_nonneg hn hp]
    exact le_of_mul_le_mul_left this (by positivity)

/-- `f_k = lim F(n,k) = 0`, since `C(n,k)² ≤ n^(2k)` and `C(2n,n) ≥ 2^n`. -/
lemma limits (k : ℕ) : Tendsto (fun n => F n k) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => by unfold F; positivity) (fun n => ?_)
    (tendsto_pow_const_div_const_pow_of_one_lt (2 * k) (by norm_num : (1 : ℝ) < 2))
  have h1 : (n.choose k : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * k) := by
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.choose_le_pow n k) 2
  exact div_le_div₀ (by positivity) h1 (by positivity) (two_pow_le n)

/-- Step 3. The companion identity for `L = 1`, multiplied by `-2`. -/
theorem series :
    HasSum (fun n : ℕ => ((3 * n + 1 : ℝ) / ((2 * n + 1) * (2 * n).choose n))) 2 := by
  have h := WZ.companion pair G_zero limits 1
  have h2 := h.const_mul (-2)
  have e0 : (-2 : ℝ) * ∑ k ∈ range 1, (0 - F 0 k) = 2 := by simp [F]
  rw [e0] at h2
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  refine h2.congr fun N => ?_
  rw [mul_sum]
  refine sum_congr rfl fun n _ => ?_
  have := (central_pos n).ne'
  have hn : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  simp only [G, prev, Nat.choose_zero_right]
  field_simp; push_cast; ring

/-- x.comb.hypergeometric.companion.solution: the pair, the sum of squares as a consequence of the
pair, and the value of the series. -/
theorem certificate :
    (∀ n k, F (n + 1) k - F n k = G n (k + 1) - G n k) ∧
    (∀ n : ℕ, ∑ k ∈ range (n + 1), n.choose k ^ 2 = (2 * n).choose n) ∧
    HasSum (fun n : ℕ => ((3 * n + 1 : ℝ) / ((2 * n + 1) * (2 * n).choose n))) 2 :=
  ⟨pair, squares, series⟩

end
end Arche.Lessons.Hypergeometric.Companion

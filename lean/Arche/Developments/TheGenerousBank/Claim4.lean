import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false

open Finset Nat

namespace Arche.Developments.TheGenerousBank.Claim4

/-!
Certificate for the claim `m4` of `dev.ana.series.e.the-generous-bank`, stated in the section
"How little is missing", with the numbers of the opening.
-/

/-- `s m` is the sum of the terms `1/k!` for `k = 0, ..., m`. -/
noncomputable def s (m : ℕ) : ℝ := ∑ k ∈ range (m + 1), 1 / (k ! : ℝ)

/-- `rest m` is the sum `1/(m+1)! + 1/(m+2)! + ...`. -/
noncomputable def rest (m : ℕ) : ℝ := ∑' k : ℕ, 1 / ((m + 1 + k)! : ℝ)

/-- The sum of all `1/k!` is `e`. -/
lemma hasSum_e : HasSum (fun k : ℕ => 1 / (k ! : ℝ)) (Real.exp 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa using h

lemma summable_rest (m : ℕ) : Summable fun k : ℕ => 1 / ((m + 1 + k)! : ℝ) := by
  simpa [add_comm] using (summable_nat_add_iff (m + 1)).2 hasSum_e.summable

lemma s_add_rest (m : ℕ) : s m + rest m = Real.exp 1 := by
  rw [← hasSum_e.tsum_eq, ← hasSum_e.summable.sum_add_tsum_nat_add (m + 1)]
  simp [s, rest, add_comm]

/-- The geometric series of the text. -/
lemma hasSum_geometric (m : ℕ) (hm : 1 ≤ m) :
    HasSum (fun k : ℕ => 1 / (m ! : ℝ) * (1 / ((m : ℝ) + 1) ^ (k + 1)))
      (1 / (m ! : ℝ) * (1 / m)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := (hasSum_geometric_of_lt_one (r := 1 / ((m : ℝ) + 1)) (by positivity)
    ((div_lt_one (by positivity)).2 (by linarith))).mul_left (1 / ((m : ℝ) + 1))
  convert h.mul_left (1 / (m ! : ℝ)) using 1
  · ext k
    rw [pow_succ, div_pow, one_pow]
    field_simp
  · congr 1
    have h1 : 1 - 1 / ((m : ℝ) + 1) = m / (m + 1) := by field_simp; ring
    rw [h1, inv_div]
    field_simp

/-- Each term of the rest is at most the term of the geometric series. -/
lemma term_le (m k : ℕ) :
    1 / ((m + 1 + k)! : ℝ) ≤ 1 / (m ! : ℝ) * (1 / ((m : ℝ) + 1) ^ (k + 1)) := by
  rw [one_div_mul_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have h := Nat.factorial_mul_pow_le_factorial (m := m) (n := k + 1)
  rw [show m + (k + 1) = m + 1 + k by ring] at h
  exact_mod_cast h

/-- The comparison of the text: the rest is smaller than the geometric series. -/
lemma rest_lt (m : ℕ) (hm : 1 ≤ m) :
    rest m < ∑' k : ℕ, 1 / (m ! : ℝ) * (1 / ((m : ℝ) + 1) ^ (k + 1)) := by
  refine (summable_rest m).tsum_lt_tsum (i := 1) (term_le m) ?_ (hasSum_geometric m hm).summable
  rw [one_div_mul_one_div]
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  have h : m ! * (m + 1) ^ (1 + 1) < (m + 1 + 1)! := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    rw [show (m + 1 + 1) * ((m + 1) * m !) = m ! * (m + 1) ^ (1 + 1) + (m + 1) * (m !) by ring]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos m) (Nat.factorial_pos m))
  exact_mod_cast h

set_option exponentiation.threshold 1000 in
/-- The claim `m4`. -/
theorem certificate :
    -- `rest m` is what is missing from `e` after the term `1/m!`
    (∀ m : ℕ, Summable (fun k : ℕ => 1 / ((m + 1 + k)! : ℝ)) ∧ Real.exp 1 - s m = rest m) ∧
    -- it is smaller than the geometric series of the text, and the value of that is `1/(m! m)`
    (∀ m : ℕ, 1 ≤ m → 0 < rest m ∧
      rest m < ∑' k : ℕ, 1 / (m ! : ℝ) * (1 / ((m : ℝ) + 1) ^ (k + 1)) ∧
      ∑' k : ℕ, 1 / (m ! : ℝ) * (1 / ((m : ℝ) + 1) ^ (k + 1)) = 1 / ((m ! : ℝ) * m) ∧
      rest m < 1 / ((m ! : ℝ) * m)) ∧
    -- after the term `1/10!` less than `1/36000000` is missing
    (36000000 < 10 ! * 10 ∧ Real.exp 1 - s 10 < 1 / 36000000) ∧
    -- the eleven terms give 2.7182818..., and these are digits of `e`
    (s 10 ∈ Set.Ico (2.7182818 : ℝ) 2.7182819 ∧
      Real.exp 1 ∈ Set.Ico (2.7182818 : ℝ) 2.7182819) ∧
    -- the banks that pay 2, 12, 365 and 1000 times
    ((1 + 1 / 2 : ℝ) ^ 2 = 2.25 ∧
      (1 + 1 / 12 : ℝ) ^ 12 ∈ Set.Ico (2.61 : ℝ) 2.62 ∧
      (1 + 1 / 12 : ℝ) ^ 13 ∈ Set.Ico (2.83 : ℝ) 2.84 ∧
      (1 + 1 / 365 : ℝ) ^ 365 ∈ Set.Ico (2.71 : ℝ) 2.72 ∧
      (1 + 1 / 1000 : ℝ) ^ 1000 ∈ Set.Ico (2.7169 : ℝ) 2.7170) := by
  have value (m : ℕ) (hm : 1 ≤ m) :
      ∑' k : ℕ, 1 / (m ! : ℝ) * (1 / ((m : ℝ) + 1) ^ (k + 1)) = 1 / ((m ! : ℝ) * m) := by
    rw [(hasSum_geometric m hm).tsum_eq, one_div_mul_one_div]
  have bound (m : ℕ) (hm : 1 ≤ m) : rest m < 1 / ((m ! : ℝ) * m) := value m hm ▸ rest_lt m hm
  have missing (m : ℕ) : Real.exp 1 - s m = rest m := by rw [← s_add_rest m]; ring
  refine ⟨fun m => ⟨summable_rest m, missing m⟩, fun m hm => ⟨?_, rest_lt m hm, value m hm,
    bound m hm⟩, ⟨by decide, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact (summable_rest m).tsum_pos (fun k => by positivity) 0 (by positivity)
  · rw [missing]
    refine (bound 10 (by norm_num)).trans ?_
    norm_num [Nat.factorial]
  · constructor <;> norm_num [s, sum_range_succ, Nat.factorial]
  · exact ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩
  · norm_num
  all_goals constructor <;> norm_num

end Arche.Developments.TheGenerousBank.Claim4

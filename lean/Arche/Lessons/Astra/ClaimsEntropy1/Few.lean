import Mathlib

noncomputable section
namespace Arche.Lessons.Astra.ClaimsEntropy1.Few

open Finset Real

def h (x : ℝ) : ℝ := x * logb 2 (1/x) + (1-x) * logb 2 (1/(1-x))

/-- Under bias p ≤ 1/2, each individual row in the lower tail has at least
the probability of an individual row with exactly k heads. -/
lemma row {n k j : ℕ} (hj : j ≤ k) (hk : k ≤ n) {p : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1-p) :
    p^k * (1-p)^(n-k) ≤ p^j * (1-p)^(n-j) := by
  have hq' := hp.trans hq
  calc
    _ = p^j * p^(k-j) * (1-p)^(n-k) := by rw [← pow_add, Nat.add_sub_of_le hj]
    _ ≤ p^j * (1-p)^(k-j) * (1-p)^(n-k) := by
      gcongr
    _ = _ := by rw [mul_assoc, ← pow_add, show k-j+(n-k) = n-j by omega]

theorem certificate (n k : ℕ) (hk : 1 ≤ k) (hn : 2*k ≤ n) :
    (∑ j ∈ range (k+1), (n.choose j : ℝ)) ≤ (2 : ℝ) ^ ((n : ℝ) * h (k/n)) := by
  have hn' : 0 < n := by omega
  have hkn : k ≤ n := by omega
  let p : ℝ := k/n
  have hp : 0 < p := by unfold p; positivity
  have hq : p ≤ 1-p := by
    have he : 2*p ≤ 1 := by
      rw [show p = (k:ℝ)/n from rfl, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul]
      exact_mod_cast hn
    linarith
  have hq' := hp.trans_le hq
  have he : (n : ℝ) * h p = logb 2 (1 / (p^k * (1-p)^(n-k))) := by
    simp only [h, one_div, logb_inv, logb_mul (by positivity : p^k ≠ 0)
      (by positivity : (1-p)^(n-k) ≠ 0), logb_pow, Nat.cast_sub hkn]
    have hk' : n * p = (k:ℝ) := by unfold p; field_simp
    linear_combination (logb 2 (1-p) - logb 2 p) * hk'
  change _ ≤ (2 : ℝ) ^ ((n : ℝ) * h p)
  rw [he, rpow_logb (by norm_num) (by norm_num) (by positivity), le_div_iff₀ (by positivity),
    sum_mul]
  calc
    _ ≤ ∑ j ∈ range (k+1), p^j * (1-p)^(n-j) * n.choose j := by
      apply sum_le_sum
      intro j hj
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (row (Nat.le_of_lt_succ (mem_range.mp hj)) hkn hp.le hq) (by positivity)
    _ ≤ ∑ j ∈ range (n+1), p^j * (1-p)^(n-j) * n.choose j :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => by positivity)
    _ = 1 := by rw [← add_pow, add_sub_cancel, one_pow]

end Arche.Lessons.Astra.ClaimsEntropy1.Few

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsAnaExchangeUniform1.Examples

open Filter Set Topology

private theorem threshold {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) {s : Set ℝ}
    (hs : a ∈ s) (hsub : s ⊆ Icc 0 a) (k : ℕ)
    (last : 1 / 100 ≤ a ^ k) (first : a ^ (k+1) < 1 / 100) :
    IsLeast {N : ℕ | ∀ n ≥ N, ∀ x ∈ s, x ^ n < 1 / 100} (k+1) := by
  constructor
  · intro n hn x hx
    exact lt_of_le_of_lt ((pow_le_pow_left₀ (hsub hx).1 (hsub hx).2 n).trans
      (pow_le_pow_of_le_one ha ha' hn)) first
  · intro N hN
    exact Nat.succ_le_of_lt (lt_of_not_ge fun le => (hN k le a hs).not_ge last)

theorem one_number :
    IsLeast {N : ℕ | ∀ n ≥ N, (1 / 10 : ℝ) ^ n < 1 / 100} 3 ∧
    IsLeast {N : ℕ | ∀ n ≥ N, ∀ x ∈ Icc (0 : ℝ) (1 / 2), x ^ n < 1 / 100} 7 ∧
    IsLeast {N : ℕ | ∀ n ≥ N, ∀ x ∈ Icc (0 : ℝ) (9 / 10), x ^ n < 1 / 100} 44 := by
  refine ⟨?_, threshold (a := 1/2) (by norm_num) (by norm_num) (by norm_num) Subset.rfl 6
      (by norm_num) (by norm_num),
    threshold (a := 9/10) (by norm_num) (by norm_num) (by norm_num) Subset.rfl 43
      (by norm_num) (by norm_num)⟩
  simpa only [Set.mem_singleton_iff, forall_eq] using threshold (a := 1/10) (s := {1/10}) (by norm_num) (by norm_num)
    (by simp) (by simp) 2 (by norm_num) (by norm_num)

private lemma first_bound (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ((n : ℝ) + 1) * (x^n * (1-x)) ≤ 1 - x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have le := mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hx.1 hx.2 (Nat.le_succ n)) (sub_nonneg.mpr hx.2)
    have h := mul_le_mul_of_nonneg_left le (show 0 ≤ (n : ℝ)+1 by positivity)
    rw [pow_succ x (n+1)]
    simp only [Nat.succ_eq_add_one] at h
    linarith

private lemma fourth_bound (n : ℕ) (hn : 2 ≤ n) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hx : 0 ≤ 1 - 1 / (n : ℝ) := by field_simp; linarith
    have hy : 0 ≤ 1 - 1 / ((n : ℝ)+1) := by field_simp; linarith
    have step : (1 + 1 / (n : ℝ)^2) * (1 - 1 / (n : ℝ)) ≤ 1 - 1 / ((n : ℝ)+1) := by
      field_simp
      nlinarith
    have bern := one_add_mul_le_pow (a := 1 / (n : ℝ)^2) (by linarith [show 0 ≤ 1 / (n : ℝ)^2 by positivity]) n
    push_cast
    rw [pow_succ]
    refine ih.trans ?_
    calc
      _ = (1 + n * (1 / (n : ℝ)^2)) * (1 - 1 / (n : ℝ)) ^ n *
          (1 - 1 / ((n : ℝ)+1)) := by field_simp; ring
      _ ≤ (1 + 1 / (n : ℝ)^2)^n * (1 - 1 / (n : ℝ)) ^ n *
          (1 - 1 / ((n : ℝ)+1)) := by gcongr
      _ ≤ _ := by rw [← mul_pow]; gcongr

end Arche.Lessons.Astra.ClaimsAnaExchangeUniform1.Examples

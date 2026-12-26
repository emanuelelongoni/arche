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

theorem which_uniform :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x^n * (1-x)) (fun _ => 0) atTop (Icc 0 1) ∧
    ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x^n * (1-x^n)) (fun _ => 0) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => Real.sin (n*x) / n) (fun _ => 0) atTop (Icc 0 1) ∧
    ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => n*x * (1-x)^n) (fun _ => 0) atTop (Icc 0 1) ∧
    (∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, x^n * (1-x) ≤ 1 / ((n : ℝ)+1)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ x ∈ Icc (0 : ℝ) 1, x^n = 1/2 ∧ x^n * (1-x^n) = 1/4) ∧
    (∀ n : ℕ, 2 ≤ n → (1 / 4 : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ n) ∧
    ∀ x ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => x^n * (1-x)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => x^n * (1-x^n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => Real.sin (n*x) / n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => n*x * (1-x)^n) atTop (𝓝 0) := by
  have low (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      x^n * (1-x) ≤ 1 / ((n : ℝ)+1) := by
    have hx0 := hx.1
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (first_bound n hx).trans (sub_le_self _ (by positivity))
  have witness (n : ℕ) (hn' : 1 ≤ n) :
      ∃ x ∈ Icc (0 : ℝ) 1, x^n = 1/2 ∧ x^n * (1-x^n) = 1/4 := by
    have hne : n ≠ 0 := by omega
    obtain ⟨x, hx, hp⟩ := intermediate_value_Icc (f := fun x : ℝ => x^n)
      (show (0 : ℝ) ≤ 1 by norm_num) (by fun_prop)
      (show (1/2 : ℝ) ∈ Icc ((0 : ℝ)^n) (1^n) by norm_num [zero_pow hne])
    change x^n = 1/2 at hp
    exact ⟨x, hx, hp, by rw [hp]; norm_num⟩
  have ha : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x^n * (1-x)) (fun _ => 0)
      atTop (Icc 0 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
      with n hn x hx
    have hx0 := hx.1
    have hx1 := sub_nonneg.mpr hx.2
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    exact lt_of_le_of_lt (low n x hx) hn
  have hc : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => Real.sin (n*x) / n) (fun _ => 0)
      atTop (Icc 0 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
      with n hn x _
    rw [Real.dist_eq, zero_sub, abs_neg, abs_div, Nat.abs_cast]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)) hn
  refine ⟨ha, ?_, hc, ?_, low, witness, fourth_bound, ?_⟩
  · intro h
    obtain ⟨n, hn, hn'⟩ := ((Metric.tendstoUniformlyOn_iff.mp h (1/4) (by norm_num)).and
      (eventually_ge_atTop 1)).exists
    obtain ⟨x, hx, _, hp⟩ := witness n hn'
    specialize hn x hx
    rw [Real.dist_eq, hp] at hn
    norm_num at hn
  · intro h
    obtain ⟨n, hn, hn'⟩ := ((Metric.tendstoUniformlyOn_iff.mp h (1/4) (by norm_num)).and
      (eventually_ge_atTop 2)).exists
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    specialize hn (1/n) ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hn1 |>.trans (by norm_num)⟩
    rw [Real.dist_eq, zero_sub, abs_neg, mul_one_div_cancel hn0.ne', one_mul] at hn
    exact hn.not_ge ((fourth_bound n hn').trans (le_abs_self _))
  · intro x hx
    refine ⟨ha.tendsto_at hx, ?_, hc.tendsto_at hx, ?_⟩
    · rcases hx.2.eq_or_lt with rfl | h
      · simp
      have t := tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 h
      simpa using t.mul (tendsto_const_nhds (x := (1 : ℝ)) |>.sub t)
    · rcases hx.1.eq_or_lt with rfl | h
      · simp
      have t := tendsto_self_mul_const_pow_of_lt_one (sub_nonneg.mpr hx.2)
        (sub_lt_self (1 : ℝ) h)
      simpa only [mul_right_comm _ _ x, zero_mul] using t.mul_const x

end Arche.Lessons.Astra.ClaimsAnaExchangeUniform1.Examples

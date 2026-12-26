import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.AnaDensityAnalysis3.Asymptotic

open Filter Real
open scoped Topology

/-- At limiting frequency one half the logarithmic growth rate is strictly
negative for every biased coin. -/
theorem log_limit {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (hne : p ≠ 1/2)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n)
    (ht : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 (1/2))) :
    Tendsto (fun n => log ((2 : ℝ)^n * p^(k n) * (1-p)^(n-k n)) / n)
      atTop (𝓝 (1/2 * log (4*p*(1-p)))) ∧ 1/2 * log (4*p*(1-p)) < 0 := by
  have hp := sub_pos.mpr h1
  let rate (x : ℝ) := log 2 + x * log p + (1-x) * log (1-p)
  constructor
  · have eq : 1/2 * log (4*p*(1-p)) = rate (1/2) := by
      rw [show (4:ℝ) = 2^2 by norm_num, log_mul (by positivity) hp.ne',
        log_mul (by positivity) h0.ne', log_pow]
      unfold rate
      push_cast
      ring
    rw [eq]
    have hr : Tendsto (fun n => rate (k n / (n:ℝ))) atTop (𝓝 (rate (1/2))) :=
      (show Continuous rate by unfold rate; fun_prop).continuousAt.tendsto.comp ht
    apply hr.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have pos : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_pow, Nat.cast_sub (hk n)]
    unfold rate
    field_simp
  · have small : 4*p*(1-p) < 1 := by
      nlinarith [sq_pos_of_ne_zero (show 1-2*p ≠ 0 by intro h; apply hne; linarith)]
    exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by positivity) small)

theorem decay {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (hne : p ≠ 1/2)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n)
    (ht : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 (1/2))) :
    Tendsto (fun n => (2 : ℝ)^n * p^(k n) * (1-p)^(n-k n)) atTop (𝓝 0) := by
  obtain ⟨hr,neg⟩ := log_limit h0 h1 hne k hk ht
  apply (Real.tendsto_exp_atBot.comp (hr.neg_mul_atTop neg
    (tendsto_natCast_atTop_atTop (R := ℝ)))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp := sub_pos.mpr h1
  simp only [Function.comp_apply, div_mul_cancel₀ _ pos.ne']
  exact Real.exp_log (by positivity)

end Arche.Lessons.Astra.AnaDensityAnalysis3.Asymptotic

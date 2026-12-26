import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.AnaDensityAnalysis3.Asymptotic

open Filter Real
open scoped Topology

/-- At limiting frequency one half the logarithmic growth rate is strictly
negative for every biased coin. -/
theorem decay {p : ℝ} (h0 : 0 < p) (h1 : p < 1) (hne : p ≠ 1/2)
    (k : ℕ → ℕ) (hk : ∀ n, k n ≤ n)
    (ht : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 (1/2))) :
    Tendsto (fun n => (2 : ℝ)^n * p^(k n) * (1-p)^(n-k n)) atTop (𝓝 0) := by
  have hp := sub_pos.mpr h1
  let rate (x : ℝ) := log 2 + x * log p + (1-x) * log (1-p)
  have neg : rate (1/2) < 0 := by
    have small : (2:ℝ)^2 * p * (1-p) < 1 := by
      nlinarith [sq_pos_of_ne_zero (show 1-2*p ≠ 0 by intro h; apply hne; linarith)]
    have l := Real.log_neg (by positivity) small
    rw [log_mul (by positivity) hp.ne', log_mul (by positivity) h0.ne', log_pow] at l
    norm_num at l
    unfold rate
    linarith
  have hr : Tendsto (fun n => rate (k n / (n:ℝ))) atTop (𝓝 (rate (1/2))) :=
    (show Continuous rate by unfold rate; fun_prop).continuousAt.tendsto.comp ht
  apply (Real.tendsto_exp_atBot.comp (hr.neg_mul_atTop neg
    (tendsto_natCast_atTop_atTop (R := ℝ)))).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  change Real.exp (rate (k n / (n:ℝ)) * n) = _
  rw [← Real.exp_log (show 0 < (2:ℝ)^n * p^(k n) * (1-p)^(n-k n) by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, Nat.cast_sub (hk n)]
  congr 1
  unfold rate
  field_simp

end Arche.Lessons.Astra.AnaDensityAnalysis3.Asymptotic

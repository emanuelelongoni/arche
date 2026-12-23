import Mathlib

/-! Auxiliary for the folder `RandomGraphs`: the probability `p = (ln n + c) / n` and some limits
with logarithms. -/

noncomputable section
open Filter Real
open scoped Topology
namespace Arche.Lessons.RandomGraphs.Logs

/-- The probability `(ln n + c) / n`. -/
def critical (c : ℝ) (n : ℕ) : ℝ := (log n + c) / n

/-- A power of the logarithm grows more slowly than `n`. -/
lemma log_pow_div (k : ℕ) : Tendsto (fun n : ℕ => log n ^ k / n) atTop (𝓝 0) :=
  (isLittleO_pow_log_id_atTop (n := k)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

/-- A power of the logarithm grows more slowly than the root of `n`. -/
lemma log_pow_div_sqrt (k : ℕ) : Tendsto (fun n : ℕ => log n ^ k / √n) atTop (𝓝 0) := by
  have h := (log_pow_div (2 * k)).sqrt
  rw [sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : 0 ≤ log n := log_natCast_nonneg n
  rw [sqrt_div (by positivity), mul_comm 2 k, pow_mul, sqrt_sq (by positivity)]

lemma log_atTop : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma critical_zero (c : ℝ) : Tendsto (critical c) atTop (𝓝 0) := by
  have h := (log_pow_div 1).add (tendsto_const_div_atTop_nhds_zero_nat c)
  rw [add_zero] at h
  refine h.congr fun n => ?_
  rw [critical, pow_one, add_div]

lemma critical_pos (c : ℝ) : ∀ᶠ n : ℕ in atTop, 0 < critical c n := by
  filter_upwards [log_atTop.eventually_gt_atTop (-c), eventually_ge_atTop 1] with n h h1
  exact div_pos (by linarith) (by exact_mod_cast h1)

lemma critical_half (c : ℝ) : ∀ᶠ n : ℕ in atTop, critical c n < 1 / 2 :=
  (critical_zero c).eventually_lt_const (by norm_num)

/-- `n p ^ 2` tends to zero. -/
lemma critical_sq (c : ℝ) : Tendsto (fun n : ℕ => (n : ℝ) * critical c n ^ 2) atTop (𝓝 0) := by
  have h := ((log_pow_div 2).add ((log_pow_div 1).const_mul (2 * c))).add
    (tendsto_const_div_atTop_nhds_zero_nat (c ^ 2))
  simp only [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by positivity
  unfold critical
  field_simp
  ring

/-- `(1 - p) ^ n` is asymptotically `exp (-c) / n`, because `n ln (1 - p) = -n p + O(n p ^ 2)`. -/
lemma pow_critical (c : ℝ) : Tendsto (fun n : ℕ => (n : ℝ) * (1 - critical c n) ^ n) atTop
    (𝓝 (exp (-c))) := by
  have err : Tendsto (fun n : ℕ => (n : ℝ) * (critical c n + log (1 - critical c n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using (critical_sq c).const_mul 2)
    filter_upwards [critical_pos c, critical_half c] with n h0 h1
    have a := abs_log_sub_add_sum_range_le (x := critical c n)
      (by rw [abs_of_pos h0]; linarith) 1
    simp only [Finset.range_one, Finset.sum_singleton, abs_of_pos h0] at a
    norm_num at a
    rw [norm_mul, norm_natCast, norm_eq_abs]
    have b : critical c n ^ 2 / (1 - critical c n) ≤ 2 * critical c n ^ 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg (critical c n)]
    calc (n : ℝ) * |critical c n + log (1 - critical c n)| ≤ n * (2 * critical c n ^ 2) :=
          mul_le_mul_of_nonneg_left (a.trans b) (Nat.cast_nonneg n)
      _ = 2 * (n * critical c n ^ 2) := by ring
  have h := ((err.const_add (-c)).rexp)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [critical_half c, eventually_ge_atTop 1] with n h1 hn
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have e : -c + n * (critical c n + log (1 - critical c n)) = log n + n * log (1 - critical c n) := by
    have : (n : ℝ) * critical c n = log n + c := by unfold critical; field_simp
    rw [mul_add, this]; ring
  rw [e, exp_add, exp_log n0, exp_natCast_mul, exp_log (by linarith)]

end Arche.Lessons.RandomGraphs.Logs

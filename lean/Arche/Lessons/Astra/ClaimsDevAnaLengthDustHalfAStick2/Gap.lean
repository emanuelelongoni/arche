import Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick2.Dust
namespace Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick2.Gap
open MeasureTheory Filter Topology Dust
noncomputable section

def stick : ℕ → ℝ
  | 0 => 1
  | n+1 => (stick n - (1/4:ℝ)^(n+1))/2

lemma formula (n : ℕ) : stick n = ((1/2:ℝ)^n + (1/4:ℝ)^n)/2 := by
  induction n with
  | zero => norm_num [stick]
  | succ n ih => rw [stick, ih, pow_succ, pow_succ]; ring

lemma total (n : ℕ) : 2^n * stick n = 1/2 + (1/2:ℝ)^n/2 := by
  rw [formula, ← mul_div_assoc, mul_add, ← mul_pow, ← mul_pow]
  norm_num
  ring

theorem where_is_the_gap :
    (∀ n : ℕ, 0 < n → stick n < 1 / 2^n) ∧ Tendsto stick atTop (𝓝 0) ∧
    (∀ n, volume.real (keep 0 1 (1/1/4) n) = 2^n * stick n) ∧
    Tendsto (fun n => 2^n * stick n) atTop (𝓝 (1/2)) ∧
    ¬ Tendsto (fun n => 2^n * stick n) atTop (𝓝 0) ∧
    (∀ n, volume.real (dust 1) ≤ 2^n * stick n) ∧ volume.real (dust 1) = 1/2 := by
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have b := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)
  have t : Tendsto (fun n => 2^n * stick n) atTop (𝓝 (1/2)) := by
    simp_rw [total]
    simpa only [zero_div, add_zero] using (a.div_const 2).const_add (1/2)
  have d : volume.real (dust 1) = 1/2 := (one_over_k 1 (by norm_num)).2.1.mpr rfl
  refine ⟨?_, ?_, ?_, t, fun z => absurd (tendsto_nhds_unique t z) (by norm_num), ?_, d⟩
  · intro n hn
    rw [formula, show (1:ℝ) / 2^n = (1/2:ℝ)^n by rw [div_pow,one_pow]]
    linarith [pow_lt_pow_left₀ (show (1/4:ℝ) < 1/2 by norm_num) (by norm_num) hn.ne']
  · simpa only [funext formula, zero_add, zero_div] using (a.add b).div_const 2
  · intro n
    rw [Dust.length _ _ _ (by norm_num) (by norm_num), total]
    ring
  · intro n
    rw [d, total]
    exact le_add_of_nonneg_right (by positivity)
end
end Arche.Lessons.Astra.ClaimsDevAnaLengthDustHalfAStick2.Gap

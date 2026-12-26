import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock1.Blocks

open MeasureTheory Set Filter Topology

noncomputable def up (n : ℕ) : ℝ → ℝ :=
  (Ioo (0 : ℝ) (1 / n)).indicator fun _ => (n : ℝ)

noncomputable def away (n : ℕ) : ℝ → ℝ :=
  (Icc (n : ℝ) (n + 1)).indicator fun _ => (1 : ℝ)

noncomputable def broad (n : ℕ) : ℝ → ℝ :=
  (Icc (0 : ℝ) n).indicator fun _ => 1 / (n : ℝ)

private lemma away_area (n : ℕ) : (∫ x, away n x) = 1 := by
  rw [away, integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  ring

private lemma away_limit (x : ℝ) : Tendsto (fun n => away n x) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop x)] with n hn
  exact (indicator_of_notMem (show x ∉ Icc (n : ℝ) (n+1) from fun h => hn.not_ge h.1) _).symm

theorem m1 :
    (∀ n : ℕ, 1 ≤ n → (∫ x, up n x) = 1 ∧ (∫ x, away n x) = 1 ∧ (∫ x, broad n x) = 1) ∧
    ∀ x : ℝ, Tendsto (fun n => up n x) atTop (𝓝 0) ∧
      Tendsto (fun n => away n x) atTop (𝓝 0) ∧ Tendsto (fun n => broad n x) atTop (𝓝 0) := by
  constructor
  · intro n hn
    have pos : 0 < (n : ℝ) := by exact_mod_cast hn
    refine ⟨?_, away_area n, ?_⟩
    · rw [up, integral_indicator_const _ measurableSet_Ioo,
        Real.volume_real_Ioo_of_le (by positivity), smul_eq_mul, sub_zero, div_mul_cancel₀ _ pos.ne']
    · rw [broad, integral_indicator_const _ measurableSet_Icc,
        Real.volume_real_Icc_of_le pos.le, smul_eq_mul, sub_zero, mul_one_div_cancel pos.ne']
  · intro x
    refine ⟨?_, away_limit x, ?_⟩
    · apply tendsto_const_nhds.congr'
      by_cases hx : 0 < x
      · filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hx)] with n hn
        exact (indicator_of_notMem (show x ∉ Ioo (0 : ℝ) (1/n) from fun h => hn.not_ge h.2.le) _).symm
      · exact Eventually.of_forall fun n =>
          (indicator_of_notMem (show x ∉ Ioo (0 : ℝ) (1/n) from fun h => hx h.1) _).symm
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
      · intro n
        simp only [broad, indicator]
        split <;> positivity
      · intro n
        simp only [broad, indicator]
        split <;> first | exact le_rfl | positivity

noncomputable def debt (n : ℕ) : ℝ → ℝ :=
  (Icc (n : ℝ) (n + 1)).indicator fun _ => (-1 : ℝ)

theorem m3 :
    (∀ n, (∫ x, debt n x) = -1) ∧
    (∀ x, Tendsto (fun n => debt n x) atTop (𝓝 0)) ∧
    (∫ x, liminf (fun n => debt n x) atTop) = 0 ∧
    ¬ (∫ x, liminf (fun n => debt n x) atTop) ≤ liminf (fun n => ∫ x, debt n x) atTop := by
  have area (n : ℕ) : (∫ x, debt n x) = -1 := by
    rw [debt, integral_indicator_const _ measurableSet_Icc,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  have limit (x : ℝ) : Tendsto (fun n => debt n x) atTop (𝓝 0) := by
    simpa [away, debt, Set.indicator_neg] using (away_limit x).neg
  have zero : (∫ x, liminf (fun n => debt n x) atTop) = 0 := by
    simp_rw [fun x => (limit x).liminf_eq]
    exact integral_zero _ _
  refine ⟨area, limit, zero, ?_⟩
  have t : Tendsto (fun n => ∫ x, debt n x) atTop (𝓝 (-1)) := by
    simp_rw [area]
    exact tendsto_const_nhds
  rw [zero, t.liminf_eq]
  norm_num

end Arche.Lessons.Astra.ClaimsDevAnaMeasureDominatedMovingBlock1.Blocks

import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopFiltersNetsSufficeManyEarlyStages1.Oscillation

open Filter Topology

theorem oscillation (x : ℝ) :
    MapClusterPt x atTop (fun n : ℕ => (-1 : ℝ)^n * (1 + 1 / n)) ↔ x = 1 ∨ x = -1 := by
  have h : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
  constructor
  · intro hc
    obtain ⟨φ, hφ, ht⟩ := hc.tendsto_subseq
    have e : |x| = 1 := tendsto_nhds_unique ht.abs (by
      apply (h.comp hφ.tendsto_atTop).congr'
      filter_upwards with n
      simp [Function.comp_apply, abs_mul, abs_pow]
      exact (abs_of_nonneg (by positivity)).symm)
    rcases le_total 0 x with hn|hn
    · exact .inl ((abs_of_nonneg hn).symm.trans e)
    · rw [abs_of_nonpos hn] at e
      exact .inr (by linarith)
  · rintro (rfl|rfl)
    · have he : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
        (show StrictMono (fun n : ℕ => 2*n) from by intro i j hij; dsimp; omega).tendsto_atTop
      apply MapClusterPt.of_comp he
      apply Tendsto.mapClusterPt
      simpa [Function.comp_def, pow_mul] using h.comp he
    · have ho : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
        (show StrictMono (fun n : ℕ => 2*n+1) from by intro i j hij; dsimp; omega).tendsto_atTop
      apply MapClusterPt.of_comp ho
      apply Tendsto.mapClusterPt
      simpa [Function.comp_def, pow_succ, pow_mul] using (h.comp ho).neg

end Arche.Lessons.Astra.ClaimsDevTopFiltersNetsSufficeManyEarlyStages1.Oscillation

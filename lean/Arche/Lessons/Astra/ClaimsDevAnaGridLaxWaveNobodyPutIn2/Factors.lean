import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn2.Factors
open MeasureTheory Set Real Filter Topology
noncomputable section

/-- The largest amplification criterion of ana.grid.waves-test (b). -/
def passes (g : ℝ → ℝ) :=
  ∃ C ≥ (0:ℝ), ∀ᶠ k in 𝓝[>] (0:ℝ), g k ≤ 1 + C*k

theorem certificate : passes (fun _ => 1) ∧ passes (fun k => 1+3*k) ∧
    ¬ passes (fun _ => 1.001) ∧ ¬ passes (fun k => 1+√k) ∧ passes (fun k => 1-k) := by
  have z : Tendsto (fun k : ℝ => k) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine ⟨⟨0, le_rfl, by simp⟩, ⟨3, by norm_num, Eventually.of_forall fun _ => le_rfl⟩,
    ?_, ?_, ⟨0,le_rfl,?_⟩⟩
  · rintro ⟨C,_,b⟩
    have h := le_of_tendsto_of_tendsto tendsto_const_nhds
      (tendsto_const_nhds.add (z.const_mul C)) b
    norm_num at h
  · rintro ⟨C,hC,b⟩
    have h : ∀ᶠ k in 𝓝[>] (0:ℝ), 1 ≤ C^2*k := by
      filter_upwards [b, self_mem_nhdsWithin] with k hk hpos
      change 0 < k at hpos
      have e : √k ≤ C*k := by linarith
      have p := pow_le_pow_left₀ (sqrt_nonneg _) e 2
      rw [sq_sqrt hpos.le] at p
      apply le_of_mul_le_mul_right _ hpos
      nlinarith
    have t := le_of_tendsto_of_tendsto tendsto_const_nhds (z.const_mul (C^2)) h
    norm_num at t
  · filter_upwards [self_mem_nhdsWithin] with k hk
    change 0 < k at hk
    linarith

end
end Arche.Lessons.Astra.ClaimsDevAnaGridLaxWaveNobodyPutIn2.Factors

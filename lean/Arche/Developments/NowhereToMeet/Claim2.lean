import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

/-!
Certificate for the claim `m2` of `dev.ana.near.nested.nowhere-to-meet`, stated in the margin note
on a walk that hesitates.
-/

namespace Arche.Developments.NowhereToMeet.Claim2

open Filter Topology Finset

/-- The claim `m2`. The `k`th step, counted from `k = 0`, is `(-1)^k / (k+1)`. -/
theorem certificate :
    -- the walk 1 - 1/2 + 1/3 - 1/4 + ... arrives
    (∃ s : ℝ, Tendsto (fun n => ∑ k ∈ range n, (-1 : ℝ) ^ k / ((k : ℝ) + 1)) atTop (𝓝 s)) ∧
    -- the length of its steps, 1 + 1/2 + 1/3 + ..., grows beyond all bounds
    Tendsto (fun n => ∑ k ∈ range n, |(-1 : ℝ) ^ k / ((k : ℝ) + 1)|) atTop atTop := by
  constructor
  · have anti : Antitone fun k : ℕ => 1 / ((k : ℝ) + 1) := fun a b h =>
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    obtain ⟨s, hs⟩ :=
      anti.tendsto_alternating_series_of_tendsto_zero tendsto_one_div_add_atTop_nhds_zero_nat
    exact ⟨s, by simpa only [mul_one_div] using hs⟩
  · refine Real.tendsto_sum_range_one_div_nat_succ_atTop.congr fun n => sum_congr rfl fun k _ => ?_
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]

end Arche.Developments.NowhereToMeet.Claim2

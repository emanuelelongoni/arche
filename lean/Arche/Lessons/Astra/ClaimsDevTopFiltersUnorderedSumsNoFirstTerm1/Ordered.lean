import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopFiltersUnorderedSumsNoFirstTerm1.Ordered

open Filter

theorem certificate (p : ℝ) (hp : 0 < p) :
    ∃ l : ℝ, Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      (-1:ℝ)^((k+1)+1) * ((k:ℝ)+1)^(-p)) atTop (nhds l) := by
  have anti : Antitone (fun k : ℕ => ((k:ℝ)+1)^(-p)) := by
    intro i j h
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (neg_nonpos.mpr hp.le)
  have top : Tendsto (fun k : ℕ => (k:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun k : ℕ => ((k:ℝ)+1)^(-p)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hp).comp top
  simpa only [pow_succ, mul_neg_one, neg_neg] using
    anti.tendsto_alternating_series_of_tendsto_zero ht

end Arche.Lessons.Astra.ClaimsDevTopFiltersUnorderedSumsNoFirstTerm1.Ordered

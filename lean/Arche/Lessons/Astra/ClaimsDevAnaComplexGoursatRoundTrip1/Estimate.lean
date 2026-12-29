import Arche.Lessons.ComplexAnalysis.Goursat

namespace Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Estimate

open Arche.Lessons.ComplexAnalysis.Goursat Metric

/-- The three oriented segment integrals are bounded using the actual diameter
of the closed triangle, even when its vertices are collinear or coincide. -/
theorem certificate (T : Tri) (f ρ : ℂ → ℂ) (c a z₀ : ℂ) (ε : ℝ)
    (hz : z₀ ∈ T.K) (hc : ContinuousOn f T.K)
    (he : ∀ z ∈ T.K, f z = c + a * (z - z₀) + ρ z)
    (hb : ∀ z ∈ T.K, ‖ρ z‖ ≤ ε * ‖z - z₀‖) :
    ‖T.J f‖ ≤ ε * Metric.diam T.K * T.P := by
  rw [← T.subtractLinear hc (c - a * z₀) a]
  apply T.estimate
  intro z h
  rw [show f z - (c - a * z₀ + z * a) = ρ z by rw [he z h]; ring]
  refine (hb z h).trans ?_
  rw [← dist_eq_norm]
  rcases le_or_gt 0 ε with hε | hε
  · exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem T.cp.isBounded h hz) hε
  · have point (y) (hy : y ∈ T.K) : y = z₀ := by
      by_contra hn
      exact (mul_neg_of_neg_of_pos hε (norm_sub_pos_iff.mpr hn)).not_ge
        ((norm_nonneg _).trans (hb y hy))
    have hd : Metric.diam T.K = 0 := by
      refine le_antisymm (diam_le_of_forall_dist_le le_rfl ?_) diam_nonneg
      intro x hx y hy
      simp [point x hx, point y hy]
    rw [hd, point z h, dist_self]

end Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Estimate

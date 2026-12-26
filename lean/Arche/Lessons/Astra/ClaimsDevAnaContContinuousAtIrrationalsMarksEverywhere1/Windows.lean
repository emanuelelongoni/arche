import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere1.Windows

open Metric Set Filter
open scoped ENNReal Topology

noncomputable def spread (f : ℝ → ℝ) (x d : ℝ) : ℝ≥0∞ :=
  ⨆ (y : ℝ) (_ : |y-x| < d) (z : ℝ) (_ : |z-x| < d), ENNReal.ofReal |f y-f z|

noncomputable def omega (f : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨅ d : ℝ, ⨅ _ : 0 < d, spread f x d

theorem window (f : ℝ → ℝ) (x d : ℝ) :
    spread f x d = ediam (f '' ball x d) := by
  apply eq_of_forall_ge_iff
  intro b
  simp only [spread, iSup_le_iff, ediam_image_le_iff, mem_ball, edist_dist, Real.dist_eq]

theorem calm (f : ℝ → ℝ) (x : ℝ) :
    omega f x = oscillation f x ∧ (ContinuousAt f x ↔ omega f x = 0) := by
  have eq : omega f x = oscillation f x := by
    apply le_antisymm
    · refine le_iInf₂ fun s hs => ?_
      obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp (show f ⁻¹' s ∈ 𝓝 x from hs)
      exact (iInf₂_le d hd : omega f x ≤ spread f x d).trans
        ((window f x d).le.trans (ediam_mono (image_subset_iff.mpr h)))
    · refine le_iInf₂ fun d hd => ?_
      rw [window]
      exact biInf_le ediam (image_mem_map (ball_mem_nhds x hd))
  exact ⟨eq, by rw [eq, Oscillation.eq_zero_iff_continuousAt]⟩

end Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere1.Windows

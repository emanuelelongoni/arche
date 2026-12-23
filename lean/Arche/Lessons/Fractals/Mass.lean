import Mathlib.Topology.MetricSpace.HausdorffDimension

open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Fractals.Mass
noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- ana.fractals.mass.proof. Bound each covering cost before taking either extremum. -/
theorem mass (μ : Measure X) {E : Set X} (_hE : MeasurableSet E)
    (hp : 0 < μ E) (_hf : μ E < ∞) (s c : ℝ≥0) (hc : 0 < c)
    (δ : ℝ≥0) (hd : 0 < δ)
    (growth : ∀ U : Set X, IsClosed U → ediam U ≤ δ → μ U ≤ c * ediam U ^ (s : ℝ)) :
    μ E / c ≤ μH[s] E ∧ 0 < μ E / c ∧ (s : ℝ≥0∞) ≤ dimH E := by
  have pos : 0 < μ E / c := ENNReal.div_pos hp.ne' ENNReal.coe_ne_top
  have bound : μ E / c ≤ μH[s] E := by
    rw [hausdorffMeasure_apply]
    refine le_iSup_of_le (δ : ℝ≥0∞) (le_iSup_of_le (ENNReal.coe_pos.mpr hd) ?_)
    refine le_iInf fun U => le_iInf fun cover => le_iInf fun small => ?_
    rw [ENNReal.div_le_iff (ENNReal.coe_ne_zero.mpr hc.ne') ENNReal.coe_ne_top,
      mul_comm, ← ENNReal.tsum_mul_left]
    have cover' : E ⊆ ⋃ i, closure (U i) :=
      cover.trans (iUnion_mono fun _ => subset_closure)
    refine (measure_mono cover').trans ((measure_iUnion_le _).trans
      (tsum_le_tsum fun i => ?_))
    rcases (U i).eq_empty_or_nonempty with h | h
    · simp [h]
    · have hcl := growth _ isClosed_closure ((ediam_closure _).trans_le (small i))
      rw [ediam_closure] at hcl
      simpa [h] using hcl
  exact ⟨bound, pos, le_dimH_of_hausdorffMeasure_ne_zero (pos.trans_le bound).ne'⟩

end
end Arche.Lessons.Fractals.Mass

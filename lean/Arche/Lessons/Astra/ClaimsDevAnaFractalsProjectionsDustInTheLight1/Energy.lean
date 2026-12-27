import Arche.Lessons.Fractals.Projections

open Set Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal
open Arche.Lessons.Fractals.Projections

namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight1.Energy

/-- One bound for all centres, including points of the support. -/
theorem uniform (μ : Measure Plane) [IsFiniteMeasure μ] {c : ℝ≥0} {s t : ℝ}
    (ht : 0 < t) (hts : t < s)
    (h : ∀ U, MeasurableSet U → μ U ≤ c * ediam U ^ s) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ x : Plane, ∫⁻ y, edist x y ^ (-t) ∂μ ≤ B := by
  obtain ⟨B, fin, bound⟩ := potential (measure_ne_top μ univ) ht hts h
  exact ⟨B, lt_top_iff_ne_top.mpr fin, bound⟩

/-- Positive mass on F suffices, even if the measure also charges its complement. -/
theorem dimension {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] (pos : 0 < μ F)
    {t : ℝ≥0} (ht : 0 < t) (h : energy t μ < ∞) :
    (t : ℝ≥0∞) ≤ dimH F :=
  dim_of_energy hF pos ht h.ne

end Arche.Lessons.Astra.ClaimsDevAnaFractalsProjectionsDustInTheLight1.Energy

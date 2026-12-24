import Mathlib

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Arche.Lessons.MeasureTheory.Fatou

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- ana.measure.fatou.proof -/
theorem fatou (μ : Measure X) (f : ℕ → X → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) :
    (∫⁻ x, liminf (fun n => f n x) atTop ∂μ) ≤
      liminf (fun n => ∫⁻ x, f n x ∂μ) atTop := by
  let g := fun k x => ⨅ n, ⨅ (_ : n ≥ k), f n x
  have hm : ∀ k, Measurable (g k) :=
    fun _ => .iInf fun n => .iInf fun _ => hf n
  have inc : Monotone g := by
    intro k l h x
    exact le_iInf fun n => le_iInf fun hn =>
      iInf₂_le n (h.trans hn)
  have tail (k : ℕ) : (∫⁻ x, g k x ∂μ) ≤
      ⨅ n, ⨅ (_ : n ≥ k), ∫⁻ x, f n x ∂μ :=
    le_iInf fun n => le_iInf fun hn =>
      lintegral_mono fun _ => iInf₂_le n hn
  simp_rw [liminf_eq_iSup_iInf_of_nat]
  exact (lintegral_iSup hm inc).le.trans (iSup_mono tail)

end Arche.Lessons.MeasureTheory.Fatou

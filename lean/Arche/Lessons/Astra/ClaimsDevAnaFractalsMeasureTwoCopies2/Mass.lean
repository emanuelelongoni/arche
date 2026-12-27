import Arche.Lessons.Fractals.Mass
import Mathlib

open MeasureTheory MeasureTheory.Measure Set Metric Filter
open scoped ENNReal NNReal Topology
namespace Arche.Lessons.Astra.ClaimsDevAnaFractalsMeasureTwoCopies2.Mass

theorem spreadTooWell {E : Set (EuclideanSpace ℝ (Fin 2))} (hE : MeasurableSet E)
    (hd : dimH E = 1) :
    ¬ ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)), μ E = 1 ∧
      ∀ U, IsClosed U → ediam U ≤ 1 → μ U ≤ 100 * ediam U ^ ((3:ℝ)/2) := by
  rintro ⟨μ, hμ, hg⟩
  have h := Arche.Lessons.Fractals.Mass.mass μ hE (by simp [hμ]) (by simp [hμ])
    (3/2) 100 (by norm_num) 1 (by norm_num) (by simpa using hg)
  have hh := h.2.2
  rw [hd, ← ENNReal.coe_one, ENNReal.coe_le_coe] at hh
  have hr := NNReal.coe_le_coe.mpr hh
  norm_num at hr

#check ENNReal.rpow_inv_natCast
#check ENNReal.pow_rpow_inv_natCast
#check ENNReal.one_lt_inv
#check ENNReal.inv_lt_one
#check ENNReal.ofReal_pow
#check ENNReal.ofReal_inv_of_pos
#check ENNReal.coe_div
#check Filter.liminf_le_of_frequently_le
#check ENNReal.inv_pow

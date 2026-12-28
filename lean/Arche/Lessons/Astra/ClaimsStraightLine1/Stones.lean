import Mathlib

namespace Arche.Lessons.Astra.ClaimsStraightLine1.Stones
noncomputable section
open MeasureTheory

theorem certificate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (e f : Ω → ℝ) (a b σ : ℝ) (he : MemLp e 2 P) (hf : MemLp f 2 P)
    (_me : ∫ ω, e ω ∂P = 0) (_mf : ∫ ω, f ω ∂P = 0)
    (ee : ∫ ω, e ω ^ 2 ∂P = σ^2) (ff : ∫ ω, f ω ^ 2 ∂P = σ^2)
    (ef : ∫ ω, e ω * f ω ∂P = 0) :
    let S := fun ω => a+b+e ω
    let D := fun ω => a-b+f ω
    (∫ ω, ((S ω + D ω)/2 - a)^2 ∂P) = σ^2/2 ∧
    (∫ ω, ((S ω - D ω)/2 - b)^2 ∂P) = σ^2/2 := by
  have aux (r : ℝ) :
      (∫ ω, (e ω ^ 2 + f ω ^ 2 + r * (e ω * f ω))/4 ∂P) = σ^2/2 := by
    have i := he.integrable_sq
    have j := hf.integrable_sq
    have k : Integrable (fun ω => e ω * f ω) P := he.integrable_mul hf
    have ij : Integrable (fun ω => e ω^2 + f ω^2) P := i.add j
    rw [integral_div, integral_add ij (k.const_mul r), integral_add i j,
      integral_const_mul, ee, ff, ef]
    ring
  constructor
  · convert aux 2 using 1
    congr 1; ext; dsimp; ring
  · convert aux (-2) using 1
    congr 1; ext; dsimp; ring
end
end Arche.Lessons.Astra.ClaimsStraightLine1.Stones

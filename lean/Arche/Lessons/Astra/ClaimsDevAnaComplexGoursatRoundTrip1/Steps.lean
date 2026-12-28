import Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Shared
import Arche.Lessons.ComplexAnalysis.Goursat
namespace Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Steps
open Arche.Lessons.ComplexAnalysis.Primitive Arche.Lessons.ComplexAnalysis.Goursat
open Shared Complex MeasureTheory Metric Set
open scoped ComplexConjugate
noncomputable section

def form (f : ℂ → ℂ) (z : ℂ) : ℂ →L[ℂ] ℂ := f z • ContinuousLinearMap.id ℂ ℂ

theorem steps :
    (∀ (f : ℂ → ℂ) (x y : ℂ) (γ : Path x y),
      curveIntegral (form f) γ.symm = -curveIntegral (form f) γ) ∧
    (∀ x y : ℂ, seg conj x y = (y-x)*(conj x + conj y)/2) ∧
    seg conj 0 4 = 8 ∧ seg conj 4 (3*I) = -7/2 + 12*I ∧ seg conj (3*I) 0 = -9/2 := by
  refine ⟨fun f _ _ γ => curveIntegral_symm (form f) γ, edge, ?_, ?_, ?_⟩
  all_goals rw [edge]; apply Complex.ext <;> norm_num
end
end Arche.Lessons.Astra.ClaimsDevAnaComplexGoursatRoundTrip1.Steps

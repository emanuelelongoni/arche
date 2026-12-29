import Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Explicit
import Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Continuous

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Table
noncomputable section

/-- Strict rounding intervals for the four finite grids and for the classical
heat equation on the closed rod. Existence is part of the continuous result. -/
theorem certificate :
    (type_of% Explicit.certificate) ∧
    (∃ u, Continuous.Solution u) ∧
    ∀ u, Continuous.Solution u →
      0.30205 < u (1/2) (1/10) ∧ u (1/2) (1/10) < 0.30215 :=
  ⟨Explicit.certificate, Continuous.exists_solution, fun _ => Continuous.certificate⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaGridHeatFortyStepsSaved1.Table

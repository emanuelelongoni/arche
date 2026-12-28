import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Shared
noncomputable section

abbrev X := Fin 4 → ℝ
abbrev Field := Fin 3 → X → ℝ
def D (i : Fin 4) (f : X → ℝ) (x : X) := fderiv ℝ f x (Pi.single i 1)
def div (E : Field) : X → ℝ := D 0 (E 0) + D 1 (E 1) + D 2 (E 2)
def curl (E : Field) : Field :=
  ![D 1 (E 2) - D 2 (E 1), D 2 (E 0) - D 0 (E 2), D 0 (E 1) - D 1 (E 0)]

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxLightTwoMeasurements1.Shared

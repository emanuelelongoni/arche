import Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral1.RationalAndRotation
namespace Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Plane
open Matrix Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral1.RationalAndRotation

theorem rational : ¬ ∃ (v : Fin 2 → ℚ) (a : ℚ), v ≠ 0 ∧ !![1, 1; 1, -1] *ᵥ v = a • v := by
  rintro ⟨v,a,hv,h⟩
  exact noRat a (square (v := v) hv h)

end Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Plane

import Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral1.RationalAndRotation
namespace Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Plane
open Matrix Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral1.RationalAndRotation

theorem rational : ¬ ∃ (v : Fin 2 → ℚ) (a : ℚ), v ≠ 0 ∧ !![1, 1; 1, -1] *ᵥ v = a • v := by
  rintro ⟨v,a,hv,h⟩
  exact noRat a (square (v := v) hv h)

noncomputable def A (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![v 0 + 4*v 1,v 0 + v 1]
noncomputable def form (g : ℝ) (x y : Fin 2 → ℝ) := x 0 * y 0 + g * x 1 * y 1

theorem weighted (g : ℝ) (_hg : 0 < g) :
    ((∀ x y, form g (A x) y = form g x (A y)) ↔ g = 4) ∧
    A ![2,1] = (3:ℝ) • ![2,1] ∧ A ![2,-1] = (-1:ℝ) • ![2,-1] ∧
    form 4 ![2,1] ![2,-1] = 0 := by
  refine ⟨⟨fun h => ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [form,A] using h ![1,0] ![0,1]
  · rintro rfl x y
    simp [form,A]
    ring
  · ext i; fin_cases i <;> norm_num [A]
  · ext i; fin_cases i <;> norm_num [A]
  · norm_num [form]

end Arche.Lessons.Astra.ClaimsLinSpectralRealSpectral2.Plane

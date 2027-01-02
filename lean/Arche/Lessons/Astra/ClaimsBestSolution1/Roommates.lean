import Arche.Lessons.GeneralMatchings.Roommates

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsBestSolution1.Roommates
noncomputable section

open Arche.Lessons.GeneralMatchings.Roommates

/-- Student numbers are zero-based. Larger ranks mean stronger preference. -/
theorem unstable (r : Fin 4 → Fin 4 → ℕ) (h : Chase r) :
    ¬ ∃ m, IsDivision m ∧ ∀ x y, ¬ Blocks r m x y := by
  rintro ⟨m, hm, stable⟩
  obtain ⟨x, y, b⟩ := blocked r h m hm
  exact stable x y b

end
end Arche.Lessons.Astra.ClaimsBestSolution1.Roommates

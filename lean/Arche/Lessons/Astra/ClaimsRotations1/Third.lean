import Arche.Lessons.Linear.SU2CoversSO3

namespace Arche.Lessons.Astra.ClaimsRotations1.Third

open Matrix Real Arche.Lessons.Linear.PolesOfRotationGroup
open Arche.Lessons.Linear.SU2CoversSO3

abbrev V := Fin 3 → ℝ
abbrev S := ↥(specialOrthogonalGroup (Fin 3) ℝ)

lemma scalar (a b : V) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (α β : ℝ) :
    (polar b hb β * polar a ha α).val.re =
      cos α * cos β - sin α * sin β * (a ⬝ᵥ b) := by
  change ((polar b hb β).val * (polar a ha α).val).re = _
  simp [polar,Arche.Lessons.Linear.SU2CoversSO3.vec,dotProduct,Fin.sum_univ_succ]
  ring

/-- The order of multiplication is second turn times first. Polar
coordinates of the product lift fix the sign of the half-angle cosine. -/
theorem certificate (a b : V) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (α β d : ℝ) (hd : a ⬝ᵥ b = cos d) :
    ∃ (c : V) (hc : c ⬝ᵥ c = 1) (γ : ℝ),
      rho b hb (2*β) * rho a ha (2*α) = rho c hc (2*γ) ∧
        cos γ = cos α * cos β - sin α * sin β * cos d := by
  obtain ⟨c,hc,γ,h⟩ := exists_polar (polar b hb β * polar a ha α)
  refine ⟨c,hc,γ,?_,?_⟩
  · rw [← pi_polar,← pi_polar,← map_mul,h,pi_polar]
  · have e := scalar a b ha hb α β
    rw [h,hd] at e
    simpa [polar,Arche.Lessons.Linear.SU2CoversSO3.vec] using e

end Arche.Lessons.Astra.ClaimsRotations1.Third

import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows2.Area
open MeasureTheory
noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Component := Plane → ℝ

def curl (P Q : Component) (z : Plane) : ℝ :=
  deriv (fun x => Q (x,z.2)) z.1 - deriv (fun y => P (z.1,y)) z.2

/-- Use the simple positively oriented boundary case of ana.flux.green,
with work on that boundary as a functional of the two components. -/
theorem work_from_area (D : Set Plane) (area : volume.real D = 10)
    (work : Component → Component → ℝ)
    (green : ∀ P Q : Component, ContDiff ℝ 1 P → ContDiff ℝ 1 Q →
      work P Q = ∫ z in D, curl P Q z) :
    work (fun _ => 0) (fun z => z.1) = 10 ∧
    work (fun z => 2*z.2) (fun _ => 0) = -20 ∧
    work (fun z => z.1^2) (fun z => z.2^2) = 0 := by
  have h₁ : curl (fun _ => 0) (fun z => z.1) = fun _ => 1 := by
    funext z
    simp [curl]
  have h₂ : curl (fun z => 2*z.2) (fun _ => 0) = fun _ => -2 := by
    funext z
    simp [curl]
  have h₃ : curl (fun z => z.1^2) (fun z => z.2^2) = fun _ => 0 := by
    funext z
    simp [curl]
  rw [green _ _ (by fun_prop) (by fun_prop), green _ _ (by fun_prop) (by fun_prop),
    green _ _ (by fun_prop) (by fun_prop), h₁, h₂, h₃]
  norm_num [setIntegral_const, area, smul_eq_mul]

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows2.Area

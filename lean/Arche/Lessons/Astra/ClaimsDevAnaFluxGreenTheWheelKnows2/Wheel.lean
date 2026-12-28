import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows2.Wheel

noncomputable section

/-- Signed travel, integrating the component of wheel velocity in the
normal direction. Each run supplies this scalar speed along its path. -/
def travel (v : ℝ → ℝ) (s t : ℝ) : ℝ := ∫ u in s..t, v u

/-- The same motion read in decreasing parameter order. -/
theorem backwards (v : ℝ → ℝ) (s t : ℝ) :
    travel v t s = -travel v s t := intervalIntegral.integral_symm _ _

/-- Apply the outside-pole formula and the area conversion for a similarity. -/
theorem read_the_wheel (v : ℝ → ℝ) (s t rod scale mapArea lakeArea : ℝ)
    (outside : mapArea = rod * travel v s t)
    (similarity : lakeArea = scale^2 * mapArea)
    (length : rod = 20) (reading : travel v s t = 3) (ratio : scale = 2) :
    mapArea = 60 ∧ lakeArea = 240 := by
  rw [similarity, outside, length, reading, ratio]
  norm_num

structure Setup where
  pole : ℝ × ℝ
  arm : ℝ
  rod : ℝ
  wheel : ℝ
  speed : ℝ → ℝ

/-- Compare any two admissible runs of the same positive-area boundary.
The predicate of admissibility can encode all the geometric constraints.
The only instrument law used is ana.flux.planimeter (a). -/
theorem what_changes (valid : Setup → Prop) (A : ℝ) (pos : 0 < A)
    (outside : ∀ r, valid r → 0 < r.rod ∧ A = r.rod * travel r.speed 0 1)
    (r s : Setup) (hr : valid r) (hs : valid s) :
    0 < travel r.speed 0 1 ∧
    (travel r.speed 0 1 = travel s.speed 0 1 ↔ r.rod = s.rod) := by
  obtain ⟨br, er⟩ := outside r hr
  obtain ⟨_, es⟩ := outside s hs
  have positive : 0 < travel r.speed 0 1 := pos_of_mul_pos_right (er ▸ pos) br.le
  refine ⟨positive, ?_⟩
  have e := er.symm.trans es
  constructor
  · intro h
    rw [← h] at e
    exact mul_right_cancel₀ positive.ne' e
  · intro h
    rw [← h] at e
    exact mul_left_cancel₀ br.ne' e

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows2.Wheel

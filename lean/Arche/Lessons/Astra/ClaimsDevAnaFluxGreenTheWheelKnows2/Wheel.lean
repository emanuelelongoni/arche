import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows2.Wheel

noncomputable section

/-- Signed travel, integrating the component of wheel velocity in the
normal direction. Each run supplies this scalar speed along its path. -/
def travel (v : ℝ → ℝ) (s t : ℝ) : ℝ := ∫ u in s..t, v u

/-- Retrace the run on the original time interval. The reversed normal
speed is the negative of the old one evaluated at the reflected time. -/
theorem backwards (v : ℝ → ℝ) (s t A rod : ℝ)
    (pos : 0 < A) (length : 0 < rod) (outside : A = rod * travel v s t) :
    let back := travel (fun u => -v (s+t-u)) s t
    back = -travel v s t ∧ back < 0 ∧ back ≠ 0 ∧ back ≠ travel v s t ∧
      rod * back = -A := by
  have forward : 0 < travel v s t := pos_of_mul_pos_right (outside ▸ pos) length.le
  have rev : travel (fun u => -v (s+t-u)) s t = -travel v s t := by
    unfold travel
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_sub_left,
      add_sub_cancel_right, add_sub_cancel_left]
  dsimp only
  rw [rev, mul_neg, ← outside]
  exact ⟨rfl, neg_neg_of_pos forward, (neg_neg_of_pos forward).ne,
    ((neg_neg_of_pos forward).trans forward).ne, rfl⟩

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

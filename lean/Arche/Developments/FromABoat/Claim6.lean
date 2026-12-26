import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FromABoat.Claim6

/-- The kinetic energy of a body with the mass `m` and the velocity `v`. -/
noncomputable def kinetic (m v : ℝ) : ℝ := 1 / 2 * m * v ^ 2

/-- Claim m6. First the car alone. Then the Earth with the mass `M`: from the road it has the velocity `0`
before and `W` after, the car `20` and `V`. The car gains the momentum `20000`, which the Earth loses. An
observer who adds `u` to all velocities finds that both energies together grow by `600000 + 20000²/(2M)`,
the same number for every `u`. For `u = -20` the Earth has the velocity `-20` before, its energy grows by
`400000 + 20000²/(2M)`, and that of the car by `200000`. -/
theorem certificate :
    (kinetic 1000 40 - kinetic 1000 20 = 600000 ∧ kinetic 1000 20 - kinetic 1000 0 = 200000) ∧
    (∀ M V W : ℝ, 0 < M → 1000 * V - 1000 * 20 = 20000 → M * W - M * 0 = -20000 →
      V = 40 ∧
      (∀ u : ℝ, (kinetic 1000 (V + u) + kinetic M (W + u)) -
        (kinetic 1000 (20 + u) + kinetic M (0 + u)) = 600000 + 20000 ^ 2 / (2 * M)) ∧
      kinetic M (W + -20) - kinetic M (0 + -20) = 400000 + 20000 ^ 2 / (2 * M) ∧
      kinetic 1000 (V + -20) - kinetic 1000 (20 + -20) = 200000) := by
  refine ⟨by norm_num [kinetic], fun M V W hM hV hW => ?_⟩
  obtain rfl : V = 40 := by linarith
  obtain rfl : W = -20000 / M := by rw [eq_div_iff hM.ne']; linarith
  refine ⟨rfl, fun u => ?_, ?_, by norm_num [kinetic]⟩
  · unfold kinetic; field_simp; ring
  · unfold kinetic; field_simp; ring

end Arche.Developments.FromABoat.Claim6

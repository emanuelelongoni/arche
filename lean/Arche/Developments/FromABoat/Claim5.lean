import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FromABoat.Claim5

/-- The velocity of the small ball after the two balls have met, divided by `v`. -/
noncomputable def factor (M m a e : ℝ) : ℝ := ((M * a - m) + e * M * (a + 1)) / (M + m)

/-- Claim m5. Upwards is positive. The big ball has the velocity `a v` and the small one `-v`; afterwards
they have `U` and `u`. Momentum is kept, and the relative velocity `u - U` is `-e` times what it was. These
two conditions hold exactly for `u = factor M m a e * v` and one `U`, namely `u - e (a + 1) v`. Then the
two numbers for `M = 600` and `m = 58`. -/
theorem certificate :
    (∀ M m a e v U u : ℝ, 0 < m → 0 < M → 0 < a → 0 < v → 0 ≤ e → e ≤ 1 →
      ((M * U + m * u = M * (a * v) + m * -v ∧ u - U = -e * (-v - a * v)) ↔
        u = factor M m a e * v ∧ U = u - e * (a + 1) * v)) ∧
    (3.50 < factor 600 58 0.75 0.8 ^ 2 ∧ factor 600 58 0.75 0.8 ^ 2 < 3.51) ∧
    (7.00 < factor 600 58 1 1 ^ 2 ∧ factor 600 58 1 1 ^ 2 < 7.01) := by
  refine ⟨fun M m a e v U u hm hM _ _ _ _ => ?_, by norm_num [factor], by norm_num [factor]⟩
  have hs : M + m ≠ 0 := by positivity
  have hf : (M + m) * (factor M m a e * v) = ((M * a - m) + e * M * (a + 1)) * v := by
    unfold factor; field_simp
  constructor
  · rintro ⟨hp, hr⟩
    refine ⟨mul_left_cancel₀ hs ?_, by linarith⟩
    rw [hf]
    linear_combination hp + M * hr
  · rintro ⟨hu, rfl⟩
    rw [← hu] at hf
    exact ⟨by linear_combination hf, by ring⟩

end Arche.Developments.FromABoat.Claim5

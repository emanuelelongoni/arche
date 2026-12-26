import Mathlib.Basic.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.BelowDecks.Claim3

/-- The place of the hat, which drifts with the water. -/
def hat (r t : ℝ) : ℝ := r * t

/-- The place of the rower: relative to the water the velocity is `-q` until the time `T` and `q` after
it, and the water adds `r`. -/
noncomputable def rower (r q T t : ℝ) : ℝ :=
  if t ≤ T then (r - q) * t else (r - q) * T + (r + q) * (t - T)

/-- Claim m3. The hat and the rower are at `0` at the time `0`. The first time after `0` at which they are
at the same place is `2T`, and this place is `2 T r`, whatever `q` is. If the way out took `T = 1/6` hour
and the place is `1` kilometre further down, the river flows at `3` kilometres per hour. -/
theorem certificate :
    (∀ r q T : ℝ, 0 < r → 0 < q → 0 < T →
      hat r 0 = 0 ∧ rower r q T 0 = 0 ∧
      IsLeast {t : ℝ | 0 < t ∧ rower r q T t = hat r t} (2 * T) ∧
      hat r (2 * T) = 2 * T * r) ∧
    (∀ r T : ℝ, T = 1 / 6 → 2 * T * r = 1 → r = 3) := by
  refine ⟨fun r q T _ hq hT => ⟨by simp [hat], by simp [rower, hT.le], ⟨⟨by linarith, ?_⟩, ?_⟩,
    by unfold hat; ring⟩, ?_⟩
  · rw [rower, ite_eq_right (by linarith), hat]; ring
  · rintro t ⟨ht, h⟩
    unfold rower hat at h
    split_ifs at h with htT
    · have h0 : q * t = 0 := by linarith
      exact absurd h0 (mul_pos hq ht).ne'
    · have h0 : q * (t - 2 * T) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h0 with h1 | h1 <;> linarith
  · rintro r T rfl h
    linarith

end Arche.Developments.BelowDecks.Claim3

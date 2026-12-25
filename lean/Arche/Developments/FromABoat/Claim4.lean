import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.FromABoat.Claim4

/-- The energy of the bodies for an observer who adds `u` to all velocities. -/
noncomputable def energy {n : ℕ} (m v : Fin n → ℝ) (u : ℝ) : ℝ := ∑ i, m i * (v i + u) ^ 2 / 2

theorem energy_expand {n : ℕ} (m v : Fin n → ℝ) (u : ℝ) :
    energy m v u = energy m v 0 + u * ∑ i, m i * v i + u ^ 2 / 2 * ∑ i, m i := by
  simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Claim m4, for `n` bodies with the velocities `v` before and `v'` after. If the energies agree for two
different values of `u`, then the momenta agree, and the energies agree for all `u`. (That the masses are
positive is not used, and so it is not assumed.) -/
theorem certificate {n : ℕ} (m v v' : Fin n → ℝ) (u₁ u₂ : ℝ) (hu : u₁ ≠ u₂)
    (h₁ : energy m v u₁ = energy m v' u₁) (h₂ : energy m v u₂ = energy m v' u₂) :
    ∑ i, m i * v i = ∑ i, m i * v' i ∧ ∀ u : ℝ, energy m v u = energy m v' u := by
  rw [energy_expand m v, energy_expand m v'] at h₁ h₂
  have hP : ∑ i, m i * v i = ∑ i, m i * v' i :=
    mul_left_cancel₀ (sub_ne_zero.2 hu) (by linear_combination h₁ - h₂)
  refine ⟨hP, fun u => ?_⟩
  rw [energy_expand m v, energy_expand m v']
  rw [hP] at h₁ ⊢
  linarith

end Arche.Developments.FromABoat.Claim4

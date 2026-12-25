import Arche.Lessons.First.W5Operators.Continuous
import Mathlib.Tactic

set_option autoImplicit false

/-!
The short vectors of `dev.ana.operators.bounded.hairs-breadth`: what a linear map without a factor
gives. Used by the claims `m2` and `m5`.
-/

namespace Arche.Developments.HairsBreadth

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The number `C` is a factor for `T`: `‖T x‖ ≤ C ‖x‖` for all `x`. The sign of `C` is free. -/
def Factor (T : V →ₗ[ℝ] W) (C : ℝ) : Prop := ∀ x, ‖T x‖ ≤ C * ‖x‖

/-- Without a factor there are vectors as short as one likes with images of length 1. As in the
text: `n` is no factor, so `‖T x‖ > n ‖x‖` for some `x`, and one divides `x` by `‖T x‖`. -/
theorem short_vectors {T : V →ₗ[ℝ] W} (h : ¬ ∃ C, Factor T C) {n : ℕ} (hn : 1 ≤ n) :
    ∃ y : V, ‖y‖ < 1 / n ∧ ‖T y‖ = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨x, hx⟩ : ∃ x, (n : ℝ) * ‖x‖ < ‖T x‖ := by
    by_contra! H
    exact h ⟨n, H⟩
  have pos : 0 < ‖T x‖ := lt_of_le_of_lt (by positivity) hx
  refine ⟨‖T x‖⁻¹ • x, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_lt_iff₀ pos, mul_one_div, lt_div_iff₀ hn',
      mul_comm]
    exact hx
  · rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ pos.ne']

/-- For values in the numbers one can have the value 1 itself: take `-y` if the value is `-1`. -/
theorem short_vectors_one {f : V →ₗ[ℝ] ℝ} (h : ¬ ∃ C, Factor f C) {n : ℕ} (hn : 1 ≤ n) :
    ∃ y : V, ‖y‖ < 1 / n ∧ f y = 1 := by
  obtain ⟨y, hy, e⟩ := short_vectors h hn
  rcases eq_or_eq_neg_of_abs_eq (Real.norm_eq_abs _ ▸ e) with e | e
  · exact ⟨y, hy, e⟩
  · exact ⟨-y, by rwa [norm_neg], by rw [map_neg, e, neg_neg]⟩

end Arche.Developments.HairsBreadth

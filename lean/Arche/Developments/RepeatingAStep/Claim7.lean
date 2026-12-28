import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

set_option autoImplicit false

open Set

namespace Arche.Developments.RepeatingAStep.Claim7

/-!
Certificate for the last sentence of the section "Points that are not numbers" of
`dev.ana.contract.banach.repeating-a-step`: without the number `L` the law of change and the starting
point need not determine what follows.
-/

/-- The law of growth `F(u) = 2 √|u - 1|`. -/
noncomputable def F (u : ℝ) : ℝ := 2 * √|u - 1|

/-- The law `f' = 2 √|f - 1|` with `f(0) = 1` has two solutions for `t ≥ 0`. -/
theorem certificate :
    -- there is no `L` for this law
    (¬ ∃ L : ℝ, ∀ u v : ℝ, |F u - F v| ≤ L * |u - v|) ∧
    -- both functions begin at 1
    ((fun _ : ℝ => (1 : ℝ)) 0 = 1 ∧ (fun t : ℝ => 1 + t ^ 2) 0 = 1) ∧
    -- both follow the law for all `t ≥ 0` (at `0` the slope is taken from the right)
    (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun _ : ℝ => (1 : ℝ)) (2 * √|1 - 1|) (Ici 0) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt (fun t : ℝ => 1 + t ^ 2) (2 * √|1 + t ^ 2 - 1|) (Ici 0) t) ∧
    -- and they differ at every `t > 0`
    (∀ t : ℝ, 0 < t → (1 : ℝ) ≠ 1 + t ^ 2) := by
  refine ⟨?_, by norm_num, fun t _ => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rintro ⟨L, h⟩
    have p : 0 < |L| + 1 := by positivity
    have := h (1 + (1 / (|L| + 1)) ^ 2) 1
    simp only [F, add_sub_cancel_left, sub_self, abs_zero, Real.sqrt_zero, mul_zero, sub_zero,
      abs_pow, abs_of_pos (one_div_pos.2 p), Real.sqrt_sq (one_div_pos.2 p).le] at this
    rw [abs_of_pos (by positivity)] at this
    have q : 2 * (|L| + 1) ≤ L := by
      have := mul_le_mul_of_nonneg_right this (sq_nonneg (|L| + 1))
      field_simp at this
      linarith
    linarith [le_abs_self L]
  · simpa using (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt
  · rw [add_sub_cancel_left, abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht]
    simpa using ((hasDerivAt_pow 2 t).const_add 1).hasDerivWithinAt (s := Ici 0)
  · have := pow_pos ht 2
    linarith

end Arche.Developments.RepeatingAStep.Claim7

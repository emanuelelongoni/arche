import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere3.Shop

private lemma near (z : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    |(round (z * d) : ℝ) / d - z| ≤ 1 / (2 * d) := by
  have h : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [div_sub' h.ne', mul_comm (d:ℝ) z, abs_div, abs_of_pos h, abs_sub_comm]
  exact (div_le_div_of_nonneg_right (abs_sub_round _) h.le).trans_eq (by ring)

private lemma price (d : ℕ) (r s : ℤ) (f : ℝ → ℝ)
    (add : ∀ x y, f (x + y) = f x + f y) (unit : f 1 = 1) (free : f (Real.sqrt 2) = 0) :
    f ((r : ℝ) / d + ((s : ℝ) / d) * Real.sqrt 2) = (r : ℝ) / d := by
  let F : ℝ →+ ℝ := ⟨⟨f, by simpa using (add 0 0).symm⟩, add⟩
  have scale (t : ℤ) (a : ℝ) : f (((t : ℝ) / d) * a) = ((t : ℝ) / d) * f a := by
    change F (((t : ℝ) / d) * a) = ((t : ℝ) / d) * F a
    simpa only [← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
      smul_eq_mul] using map_rat_smul F ((t : ℚ) / d) a
  rw [add, scale s, free, mul_zero, add_zero]
  simpa [unit] using scale r 1

theorem certificate (x y : ℝ) (d : ℕ) (hd : 1 ≤ d) :
    (∃ r s : ℤ, |(r : ℝ) / d - y| ≤ 1 / (2 * d) ∧
      |(r : ℝ) / d + ((s : ℝ) / d) * Real.sqrt 2 - x| ≤ Real.sqrt 2 / (2 * d)) ∧
    (∀ (r s : ℤ) (f : ℝ → ℝ), (∀ a b, f (a + b) = f a + f b) →
      f 1 = 1 → f (Real.sqrt 2) = 0 →
      f ((r : ℝ) / d + ((s : ℝ) / d) * Real.sqrt 2) = (r : ℝ) / d) := by
  let r := round (y * d)
  let z := (x - (r : ℝ) / d) / Real.sqrt 2
  let s := round (z * d)
  refine ⟨⟨r,s,near y hd,?_⟩,price d⟩
  have h : 0 < Real.sqrt 2 := by positivity
  rw [show (r : ℝ) / d + ((s : ℝ) / d) * Real.sqrt 2 - x =
    ((s : ℝ) / d - z) * Real.sqrt 2 by
      unfold z
      rw [sub_mul, div_mul_cancel₀ _ h.ne']
      ring, abs_mul, abs_of_pos h]
  exact (mul_le_mul_of_nonneg_right (near z hd) h.le).trans_eq (by ring)

end Arche.Lessons.Astra.ClaimsDevAnaContContinuousAtIrrationalsMarksEverywhere3.Shop

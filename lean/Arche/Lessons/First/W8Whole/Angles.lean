import Mathlib
import Arche.Lessons.First.W8Whole.Minimal

/-!
# Angles with a rational cosine

Certifies `x.nt.whole.angles.solution`. Mathlib's own version of the theorem (`niven`) is not used.
-/

namespace Arche.Lessons.First.W8Whole.Angles

open Polynomial Real

/-- `ζ = cos (2πr) + i sin (2πr)`. -/
noncomputable def zeta (r : ℚ) : ℂ := Complex.cos (2 * π * r) + Complex.sin (2 * π * r) * Complex.I

/-- For `r = a/b` we have `ζ^b = 1`. -/
theorem zeta_pow (a : ℤ) {b : ℕ} (hb : 1 ≤ b) : zeta (a / b) ^ b = 1 := by
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have h : (b : ℂ) * (2 * π * ((a / b : ℚ) : ℂ)) = a * (2 * π) := by
    push_cast
    field_simp
  rw [zeta, Complex.cos_add_sin_mul_I_pow, h, Complex.cos_int_mul_two_pi]
  have : Complex.sin (a * (2 * π)) = 0 := by
    have := Complex.sin_int_mul_pi (a * 2)
    push_cast at this
    rwa [mul_assoc] at this
  rw [this, zero_mul, add_zero]

/-- A root of `X^b - 1` is an algebraic integer. -/
theorem root_whole {z : ℂ} {b : ℕ} (hb : 1 ≤ b) (h : z ^ b = 1) : IsIntegral ℤ z :=
  ⟨X ^ b - C 1, monic_X_pow_sub_C 1 (by omega), by simp [h]⟩

theorem zeta_add_inv (r : ℚ) : zeta r + (zeta r)⁻¹ = ((2 * cos (2 * π * r) : ℝ) : ℂ) := by
  have h : (zeta r)⁻¹ = Complex.cos (2 * π * r) - Complex.sin (2 * π * r) * Complex.I := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [zeta]
    linear_combination Complex.sin_sq_add_cos_sq (2 * π * r)
      - Complex.sin (2 * π * r) ^ 2 * Complex.I_sq
  rw [h, zeta]
  push_cast
  ring

/-- Step 1, which is part (a). -/
theorem step1 (r : ℚ) : IsIntegral ℤ ((2 * cos (2 * π * r) : ℝ) : ℂ) := by
  have h : zeta r ^ r.den = 1 := by
    have := zeta_pow r.num r.den_pos
    rwa [Rat.num_div_den] at this
  have h' : (zeta r)⁻¹ ^ r.den = 1 := by rw [inv_pow, h, inv_one]
  rw [← zeta_add_inv]
  exact Minimal.add_whole (root_whole r.den_pos h) (root_whole r.den_pos h')

/-- Step 2: a rational cosine is one of five numbers, since its double is an integer between `-2`
and `2`. -/
theorem at_most_five {r q : ℚ} (h : cos (2 * π * r) = q) :
    q = 0 ∨ q = 1 / 2 ∨ q = -(1 / 2) ∨ q = 1 ∨ q = -1 := by
  have hw := step1 r
  rw [h] at hw
  obtain ⟨c, hc⟩ := Arche.Lessons.Characters.Integers.integers.2.2 (2 * q) (by
    convert hw using 1
    push_cast
    rfl)
  have h1 : (q : ℝ) ≤ 1 := h ▸ cos_le_one _
  have h2 : (-1 : ℝ) ≤ q := h ▸ neg_one_le_cos _
  have h1 : q ≤ 1 := by exact_mod_cast h1
  have h2 : -1 ≤ q := by exact_mod_cast h2
  have h3 : c ≤ 2 := by exact_mod_cast (by linarith : (c : ℚ) ≤ 2)
  have h4 : -2 ≤ c := by exact_mod_cast (by linarith : (-2 : ℚ) ≤ c)
  have hq : q = c / 2 := by linarith
  subst hq
  interval_cases c <;> norm_num

/-- Step 2: the five values occur, for `r = 1/4, 1/6, 1/3, 0, 1/2`. -/
theorem five_occur :
    cos (2 * π * (1 / 4 : ℚ)) = 0 ∧ cos (2 * π * (1 / 6 : ℚ)) = 1 / 2 ∧
    cos (2 * π * (1 / 3 : ℚ)) = -(1 / 2) ∧ cos (2 * π * (0 : ℚ)) = 1 ∧
    cos (2 * π * (1 / 2 : ℚ)) = -1 := by
  refine ⟨?_, ?_, ?_, by simp, ?_⟩
  · rw [show 2 * π * ((1 / 4 : ℚ) : ℝ) = π / 2 by push_cast; ring, cos_pi_div_two]
  · rw [show 2 * π * ((1 / 6 : ℚ) : ℝ) = π / 3 by push_cast; ring, cos_pi_div_three]
  · rw [show 2 * π * ((1 / 3 : ℚ) : ℝ) = π - π / 3 by push_cast; ring, cos_pi_sub,
      cos_pi_div_three]
  · rw [show 2 * π * ((1 / 2 : ℚ) : ℝ) = π by push_cast; ring, cos_pi]

/-- Step 2, which is part (b). -/
theorem step2 : {q : ℚ | ∃ r : ℚ, cos (2 * π * r) = q} = {0, 1 / 2, -(1 / 2), 1, -1} := by
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨r, hr⟩ => at_most_five hr, ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := five_occur
  rintro (rfl | rfl | rfl | rfl | rfl)
  · exact ⟨_, h1.trans (by norm_num)⟩
  · exact ⟨_, h2.trans (by norm_num)⟩
  · exact ⟨_, h3.trans (by norm_num)⟩
  · exact ⟨_, h4.trans (by norm_num)⟩
  · exact ⟨_, h5.trans (by norm_num)⟩

/-- Step 3, which is part (c). No positive multiple of an angle with cosine `1/3` is a whole number
of full turns. -/
theorem step3 {t : ℝ} (ht : cos t = 1 / 3) : ¬ ∃ (k : ℕ) (l : ℤ), 1 ≤ k ∧ k * t = l * (2 * π) := by
  rintro ⟨k, l, hk, h⟩
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have h1 : t = 2 * π * ((l / k : ℚ) : ℝ) := by
    push_cast
    field_simp
    linarith
  have h2 : cos (2 * π * ((l / k : ℚ) : ℝ)) = ((1 / 3 : ℚ) : ℝ) := by
    rw [← h1, ht]; norm_num
  have := at_most_five h2
  norm_num at this

/-- `x.nt.whole.angles.solution`, parts (a), (b) and (c). -/
theorem angles :
    (∀ r : ℚ, IsIntegral ℤ ((2 * cos (2 * π * r) : ℝ) : ℂ)) ∧
    {q : ℚ | ∃ r : ℚ, cos (2 * π * r) = q} = {0, 1 / 2, -(1 / 2), 1, -1} ∧
    ∀ t : ℝ, cos t = 1 / 3 → ¬ ∃ (k : ℕ) (l : ℤ), 1 ≤ k ∧ k * t = l * (2 * π) :=
  ⟨step1, step2, fun _ => step3⟩

end Arche.Lessons.First.W8Whole.Angles

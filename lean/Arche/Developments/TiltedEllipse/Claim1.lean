import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.TiltedEllipse.Claim1

open Matrix

/-!
Certificate for the claim `m1` of `dev.lin.spectral.symmetric.tilted-ellipse`, stated in the opening
and in the section "The longest and the shortest way".
-/

/-- The left side of the equation of the curve, `5x² + 8xy + 5y²`. -/
def q (x y : ℝ) : ℝ := 5 * x ^ 2 + 8 * x * y + 5 * y ^ 2

/-- The distance of the point `(x, y)` from the origin. -/
noncomputable def dist0 (x y : ℝ) : ℝ := √(x ^ 2 + y ^ 2)

/-- The form as a combination of two squares. -/
theorem q_eq (x y : ℝ) : q x y = 9 / 2 * (x + y) ^ 2 + 1 / 2 * (x - y) ^ 2 := by
  unfold q; ring

/-- The claim `m1`. -/
theorem certificate :
    -- the two squares
    (∀ x y : ℝ, q x y = 9 / 2 * (x + y) ^ 2 + 1 / 2 * (x - y) ^ 2) ∧
    -- the values on the unit circle: between 1 and 9, with the two cases of equality
    (∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 →
      1 ≤ q x y ∧ q x y ≤ 9 ∧ (q x y = 9 ↔ x = y) ∧ (q x y = 1 ↔ x = -y)) ∧
    -- both cases occur on the unit circle
    ((∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ x = y) ∧ (∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧ x = -y)) ∧
    -- the points of the curve: distances between 1 and 3; 1 exactly on the line of `(1, 1)`,
    -- 3 exactly on the line of `(1, -1)`
    (∀ x y : ℝ, q x y = 9 →
      1 ≤ dist0 x y ∧ dist0 x y ≤ 3 ∧
      (dist0 x y = 1 ↔ ∃ t : ℝ, (x, y) = t • ((1, 1) : ℝ × ℝ)) ∧
      (dist0 x y = 3 ↔ ∃ t : ℝ, (x, y) = t • ((1, -1) : ℝ × ℝ))) ∧
    -- both distances are reached on the curve
    ((∃ x y : ℝ, q x y = 9 ∧ dist0 x y = 1) ∧ (∃ x y : ℝ, q x y = 9 ∧ dist0 x y = 3)) ∧
    -- the matrix with 3 in place of 4
    (!![5, 3; 3, 5] *ᵥ ![1, 1] = (8 : ℝ) • (![1, 1] : Fin 2 → ℝ) ∧
      !![5, 3; 3, 5] *ᵥ ![1, -1] = (2 : ℝ) • (![1, -1] : Fin 2 → ℝ)) := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : (√2 / 2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, h2]; norm_num
  refine ⟨q_eq, fun x y h => ?_, ⟨⟨√2 / 2, √2 / 2, ?_, rfl⟩, ⟨√2 / 2, -(√2 / 2), ?_, by ring⟩⟩,
    fun x y h => ?_, ⟨⟨√2 / 2, √2 / 2, ?_, ?_⟩, ⟨3 * (√2 / 2), -(3 * (√2 / 2)), ?_, ?_⟩⟩, ?_, ?_⟩
  · have e9 : q x y = 9 - 4 * (x - y) ^ 2 := by unfold q; linear_combination 9 * h
    have e1 : q x y = 1 + 4 * (x + y) ^ 2 := by unfold q; linear_combination h
    refine ⟨by nlinarith [sq_nonneg (x + y)], by nlinarith [sq_nonneg (x - y)], ?_, ?_⟩
    · constructor
      · intro hq
        have : (x - y) ^ 2 = 0 := by linarith
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      · rintro rfl
        rw [e9]; ring
    · constructor
      · intro hq
        have : (x + y) ^ 2 = 0 := by linarith
        exact eq_neg_of_add_eq_zero_left (pow_eq_zero_iff two_ne_zero |>.1 this)
      · rintro rfl
        rw [e1]; ring
  · rw [hs]; norm_num
  · rw [neg_sq, hs]; norm_num
  · have e9 : 9 * (x ^ 2 + y ^ 2) = 9 + 4 * (x - y) ^ 2 := by unfold q at h; linear_combination h
    have e1 : x ^ 2 + y ^ 2 = 9 - 4 * (x + y) ^ 2 := by unfold q at h; linear_combination h
    unfold dist0
    refine ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (x - y)]),
      Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [sq_nonneg (x + y)]⟩, ?_, ?_⟩
    · rw [Real.sqrt_eq_one]
      constructor
      · intro hd
        have : (x - y) ^ 2 = 0 := by linarith
        have hxy : x = y := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
        exact ⟨x, by simp [hxy]⟩
      · rintro ⟨t, ht⟩
        simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        nlinarith
    · rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by norm_num)]
      constructor
      · intro hd
        have : (x + y) ^ 2 = 0 := by linarith
        have hxy : y = -x := eq_neg_of_add_eq_zero_right (pow_eq_zero_iff two_ne_zero |>.1 this)
        exact ⟨x, by simp [hxy]⟩
      · rintro ⟨t, ht⟩
        simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_neg, Prod.mk.injEq] at ht
        obtain ⟨rfl, rfl⟩ := ht
        nlinarith
  · unfold q; linear_combination 18 * hs
  · unfold dist0; rw [hs]; norm_num
  · unfold q; linear_combination 18 * hs
  · unfold dist0
    rw [neg_sq, mul_pow, hs, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num
  · ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Arche.Developments.TiltedEllipse.Claim1

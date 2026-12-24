import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-!
# The contraction of Asano

A polynomial `A + B z + C w + D z w` without zeros in the open unit discs keeps this property if
the mixed terms are dropped, or multiplied by a real number between `-1` and `1`.
-/

namespace Arche.Lessons.IsingModel.Contraction

open Complex

/-- The polynomial `A + B z + C w + D z w` has no zero in the product of the open unit discs. -/
def NoZero (A B C D : ℂ) : Prop :=
  ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → A + B * z + C * w + D * z * w ≠ 0

/-- A quadratic polynomial is a product of linear factors, by the fundamental theorem of
algebra: the two roots have the sum `-E / D` and the product `A / D`. -/
lemma two_roots (A E D : ℂ) (hD : D ≠ 0) :
    ∃ r s : ℂ, A + E * r + D * r ^ 2 = 0 ∧ A + E * s + D * s ^ 2 = 0 ∧ D * (r * s) = A := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (E ^ 2 - 4 * D * A) (n := 2) (by norm_num)
  refine ⟨(-E + t) / (2 * D), (-E - t) / (2 * D), ?_, ?_, ?_⟩
  · field_simp
    linear_combination ht
  · field_simp
    linear_combination ht
  · field_simp
    linear_combination -ht

/-- Step 1, the comparison of the outer coefficients. -/
lemma outer_coefficients {A B C D : ℂ} (h : NoZero A B C D) : A ≠ 0 ∧ ‖D‖ ≤ ‖A‖ := by
  have hA : A ≠ 0 := by simpa using h 0 0 (by simp) (by simp)
  refine ⟨hA, ?_⟩
  rcases eq_or_ne D 0 with hD | hD
  · simp [hD]
  -- the diagonal `z = w`
  have hroot : ∀ r : ℂ, A + (B + C) * r + D * r ^ 2 = 0 → 1 ≤ ‖r‖ := by
    intro r hr
    by_contra hlt
    exact h r r (not_le.1 hlt) (not_le.1 hlt) (by linear_combination hr)
  obtain ⟨r, s, hr, hs, hrs⟩ := two_roots A (B + C) D hD
  have h1 : 1 ≤ ‖r‖ * ‖s‖ := one_le_mul_of_one_le_of_one_le (hroot r hr) (hroot s hs)
  calc ‖D‖ ≤ ‖D‖ * (‖r‖ * ‖s‖) := le_mul_of_one_le_right (norm_nonneg _) h1
    _ = ‖A‖ := by rw [← hrs, norm_mul, norm_mul]

/-- Step 1: the mixed terms may be dropped. -/
theorem asano {A B C D : ℂ} (h : NoZero A B C D) {z : ℂ} (hz : ‖z‖ < 1) : A + D * z ≠ 0 := by
  obtain ⟨hA, hDA⟩ := outer_coefficients h
  intro h0
  rcases eq_or_ne D 0 with hD | hD
  · exact hA (by simpa [hD] using h0)
  have hlt : ‖D * z‖ < ‖D‖ := by
    rw [norm_mul]
    exact mul_lt_of_lt_one_right (norm_pos_iff.2 hD) hz
  have heq : ‖A‖ = ‖D * z‖ := by rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
  linarith

/-- Step 2: the special polynomial `1 + a z + a w + z w`. -/
lemma special {a : ℝ} (ha : -1 ≤ a) (ha' : a ≤ 1) : NoZero 1 a a 1 := by
  intro z w hz hw h0
  have hw2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  have hdiff : ‖1 + a * w‖ ^ 2 - ‖a + w‖ ^ 2 = (1 - a ^ 2) * (1 - ‖w‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, add_im, one_re, one_im,
      mul_re, mul_im, ofReal_re, ofReal_im]
    ring
  have hle : ‖(a : ℂ) + w‖ ≤ ‖1 + a * w‖ := by
    have : 0 ≤ (1 - a ^ 2) * (1 - ‖w‖ ^ 2) := mul_nonneg (by nlinarith) (by linarith)
    exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
  have haw : ‖(a : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg w) (abs_le.2 ⟨ha, ha'⟩)) hw
  have hne : 1 + (a : ℂ) * w ≠ 0 := by
    intro h1
    have : ‖(a : ℂ) * w‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h1, norm_neg, norm_one]
    linarith
  have hlt : ‖((a : ℂ) + w) * z‖ < ‖1 + (a : ℂ) * w‖ := by
    rw [norm_mul]
    calc ‖(a : ℂ) + w‖ * ‖z‖ ≤ ‖1 + (a : ℂ) * w‖ * ‖z‖ :=
          mul_le_mul_of_nonneg_right hle (norm_nonneg z)
      _ < ‖1 + (a : ℂ) * w‖ := mul_lt_of_lt_one_right (norm_pos_iff.2 hne) hz
  have h2 : 1 + (a : ℂ) * w = -(((a : ℂ) + w) * z) := by linear_combination h0
  rw [h2, norm_neg] at hlt
  exact lt_irrefl _ hlt

/-- Step 3: multiply by the special polynomial and contract twice. -/
theorem damp {A B C D : ℂ} (h : NoZero A B C D) {a : ℝ} (ha : -1 ≤ a) (ha' : a ≤ 1) :
    NoZero A (a * B) (a * C) D := by
  -- the first contraction, in the variables `z₁` and `z₂`
  have first : ∀ z w₁ w₂ : ℂ, ‖z‖ < 1 → ‖w₁‖ < 1 → ‖w₂‖ < 1 →
      (A + C * w₁) * (1 + a * w₂) + (B + D * w₁) * (a + w₂) * z ≠ 0 := by
    intro z w₁ w₂ hz hw₁ hw₂
    refine asano (B := (B + D * w₁) * (1 + a * w₂)) (C := (A + C * w₁) * (a + w₂)) ?_ hz
    intro z₁ z₂ hz₁ hz₂ h0
    refine mul_ne_zero (h z₁ w₁ hz₁ hw₁) (special ha ha' z₂ w₂ hz₂ hw₂) ?_
    linear_combination h0
  -- the second contraction, in the variables `w₁` and `w₂`
  intro z w hz hw h0
  refine asano (A := A + a * B * z) (B := C + a * D * z) (C := a * A + B * z)
    (D := a * C + D * z) ?_ hw ?_
  · intro w₁ w₂ hw₁ hw₂ h1
    exact first z w₁ w₂ hz hw₁ hw₂ (by linear_combination h1)
  · linear_combination h0

/-- Both parts of the contraction lemma, certifying `prob.ising.contraction.proof`. -/
theorem contraction (A B C D : ℂ)
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 → A + B * z + C * w + D * z * w ≠ 0) :
    (∀ z : ℂ, ‖z‖ < 1 → A + D * z ≠ 0) ∧
      ∀ a : ℝ, -1 ≤ a → a ≤ 1 → ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
        A + a * B * z + a * C * w + D * z * w ≠ 0 :=
  ⟨fun _ hz => asano h hz, fun _ ha ha' => damp h ha ha'⟩

end Arche.Lessons.IsingModel.Contraction

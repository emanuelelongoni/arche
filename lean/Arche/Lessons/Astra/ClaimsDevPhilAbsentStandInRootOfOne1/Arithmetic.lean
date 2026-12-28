import Mathlib

open Filter Topology Set
namespace Arche.Lessons.Astra.ClaimsDevPhilAbsentStandInRootOfOne1.Arithmetic

theorem m1 :
    (1 / 0 : ℚ) = 0 ∧ (¬ ∃ x : ℚ, x * 0 = 1) ∧ (2 - 3 : ℕ) = 0 ∧
    Real.sqrt (-4) = 0 := by
  norm_num [Real.sqrt_eq_zero_of_nonpos]

theorem m3 :
    let a : ℚ := 1
    let b : ℚ := 1
    (a+b)*(a-b) = b*(a-b) ∧ (a+b)*(a-b) = 0 ∧ b*(a-b) = 0 ∧
    (∀ x y c : ℚ, x = y → x/c = y/c) ∧
    (a+b)*(a-b)/(a-b) = 0 ∧ b*(a-b)/(a-b) = 0 ∧
    (∀ x c : ℚ, c ≠ 0 → x*c/c = x) ∧
    (∀ x : ℚ, x*0/0 = 0) ∧ a+b ≠ b := by
  refine ⟨?_, ?_, ?_, fun _ _ _ h => by rw [h], ?_, ?_,
    fun _ _ h => mul_div_cancel_right₀ _ h, ?_, ?_⟩ <;> norm_num

theorem m4 (a b c : ℕ) :
    (b ≤ a → a - b + b = a) ∧ (a < b → a - b = 0) ∧
    (a - b ≤ c ↔ a ≤ c + b) := by omega

theorem m5 :
    (∀ a b c : ℚ, (a+b)/c = a/c + b/c) ∧
    (∀ a b : ℚ, a/b*b = a ↔ b ≠ 0 ∨ a = 0) ∧ (1/0*0 : ℚ) ≠ 1 ∧
    (∀ a : ℚ, 1/(1/a) = a) ∧
    (∀ a b c : ℚ, c ≠ 0 → (a*c)/(b*c) = a/b) ∧
    ((1*0)/(1*0) : ℚ) ≠ 1/1 := by
  refine ⟨fun _ _ _ => add_div .., ?_, by norm_num, ?_, ?_, by norm_num⟩
  · intro a b
    by_cases h : b = 0
    · simp [h, eq_comm]
    · simp [h]
  · simp
  · intro a b c h
    exact mul_div_mul_right _ _ h

theorem m6 (q : ℚ → ℚ → ℚ) (hq : ∀ a b, b ≠ 0 → q a b = a/b) :
    (∀ a b c d, q a b * q c d = q (a*c) (b*d)) ↔ ∀ a, q a 0 = 0 := by
  constructor
  · intro h a
    have e := h a 0 1 2
    rw [hq 1 2 (by norm_num), mul_one, zero_mul] at e
    linarith
  · intro h a b c d
    have eq (x y) : q x y = x/y := by
      by_cases hy : y = 0
      · simp [hy, h]
      · exact hq _ _ hy
    rw [eq, eq, eq, div_mul_div_comm]

end Arche.Lessons.Astra.ClaimsDevPhilAbsentStandInRootOfOne1.Arithmetic

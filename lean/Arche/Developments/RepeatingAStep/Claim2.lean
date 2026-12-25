import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.RepeatingAStep.Claim2

/-!
Certificate for the claim `m2` of `dev.ana.contract.banach.repeating-a-step`, stated in the section
"The place may be missing".

`T^[n] 2` is the place of the walk from 2 after `n` steps.
-/

/-- The step `1 + 1/x`. -/
noncomputable def T (x : ℝ) : ℝ := 1 + 1 / x

/-- The claim `m2`. -/
theorem certificate :
    -- `T` maps the numbers from 3/2 to 2 into themselves
    (∀ x ∈ Set.Icc (3 / 2 : ℝ) 2, T x ∈ Set.Icc (3 / 2 : ℝ) 2) ∧
    -- and is a contraction there with the factor 4/9
    (∀ x ∈ Set.Icc (3 / 2 : ℝ) 2, ∀ y ∈ Set.Icc (3 / 2 : ℝ) 2, |T x - T y| ≤ 4 / 9 * |x - y|) ∧
    -- its only fixed point there
    ((1 + √5) / 2 ∈ Set.Icc (3 / 2 : ℝ) 2 ∧
      ∀ x ∈ Set.Icc (3 / 2 : ℝ) 2, T x = x ↔ x = (1 + √5) / 2) ∧
    -- the first five steps of the walk from 2
    (T^[1] 2 = 3 / 2 ∧ T^[2] 2 = 5 / 3 ∧ T^[3] 2 = 8 / 5 ∧ T^[4] 2 = 13 / 8 ∧
      T^[5] 2 = 21 / 13) ∧
    -- `T` maps rational numbers (other than 0, where `1/x` has no meaning) to rational numbers
    (∀ r : ℚ, r ≠ 0 → ∃ s : ℚ, T r = s) ∧
    -- no rational number satisfies `x² = x + 1`
    (∀ r : ℚ, r ^ 2 ≠ r + 1) := by
  have sq : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have nn : 0 ≤ √5 := Real.sqrt_nonneg 5
  refine ⟨?_, ?_, ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro x ⟨h1, h2⟩
    have pos : 0 < x := by linarith
    have a : 1 / 2 ≤ 1 / x := one_div_le_one_div_of_le pos h2
    have b : 1 / x ≤ 1 / (3 / 2) := one_div_le_one_div_of_le (by norm_num) h1
    constructor <;> unfold T <;> norm_num at a b ⊢ <;> linarith
  · rintro x ⟨hx, -⟩ y ⟨hy, -⟩
    have px : 0 < x := by linarith
    have py : 0 < y := by linarith
    have e : T x - T y = (y - x) / (x * y) := by unfold T; field_simp; ring
    rw [e, abs_div, abs_of_pos (mul_pos px py), abs_sub_comm y x, div_le_iff₀ (mul_pos px py)]
    have h : 9 / 4 ≤ x * y := by nlinarith
    nlinarith [abs_nonneg (x - y)]
  · rintro x ⟨hx, -⟩
    have px : x ≠ 0 := by linarith
    have e : T x = x ↔ x ^ 2 = x + 1 := by
      unfold T
      field_simp
      constructor <;> intro h <;> linarith
    rw [e]
    constructor
    · intro h
      have f : (x - (1 + √5) / 2) * (x - (1 - √5) / 2) = 0 := by nlinarith
      rcases mul_eq_zero.1 f with h | h <;> linarith
    · rintro rfl
      nlinarith
  · simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, T]
    norm_num
  · intro r _
    exact ⟨1 + 1 / r, by unfold T; push_cast; rfl⟩
  · intro r h
    have h' : (2 * (r : ℝ) - 1) ^ 2 = 5 := by
      have : (r : ℝ) ^ 2 = r + 1 := by exact_mod_cast h
      linarith
    refine Nat.prime_five.irrational_sqrt ⟨|2 * r - 1|, ?_⟩
    push_cast
    rw [← h', Real.sqrt_sq_eq_abs]

end Arche.Developments.RepeatingAStep.Claim2

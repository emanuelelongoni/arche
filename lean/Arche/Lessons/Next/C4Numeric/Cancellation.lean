import Arche.Lessons.Next.C4Numeric.Digits
import Mathlib.Analysis.Real.Sqrt

/-!
`x.lin.numeric.cancellation.solution`: two formulas for the smaller zero of `x² - 2bx + 1`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.Cancellation

open Arche.Lessons.Next.C4Numeric.Digits

/-- The root `√(b² - 1)`, rounded after each operation. -/
noncomputable def root (rd : ℝ → ℝ) (b : ℝ) : ℝ := rd (√(rd (rd (b * b) - 1)))

/-- The formula `b - √(b² - 1)`, rounded after each operation. -/
noncomputable def subtractWay (rd : ℝ → ℝ) (b : ℝ) : ℝ := rd (b - root rd b)

/-- The formula `1 / (b + √(b² - 1))`, rounded after each operation. -/
noncomputable def divideWay (rd : ℝ → ℝ) (b : ℝ) : ℝ := rd (1 / rd (b + root rd b))

/-- `2499` is rounded to `2500`. -/
theorem round_2499 (z : ℝ) : Nearest 10 3 2499 z ↔ z = 2500 :=
  near3 250 1 (mem3 250 1 (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) (by rw [abs_lt]; norm_num) z

/-- Step 1: `b² = 2500` is exact, `2499` is rounded to `2500`, and the root is `50`. -/
theorem root_fifty {rd : ℝ → ℝ} (h : IsRounding 10 3 rd) :
    rd (50 * 50) = 2500 ∧ rd (2500 - 1) = 2500 ∧ root rd 50 = 50 := by
  have h1 : rd (50 * 50) = 2500 := by
    rw [show (50 * 50 : ℝ) = 2500 by norm_num]
    exact h.fix (mem3 250 1 (by norm_num) (by norm_num) (by norm_num))
  have h2 : rd (2500 - 1) = 2500 := by
    rw [show (2500 - 1 : ℝ) = 2499 by norm_num]
    exact (round_2499 _).1 (h 2499)
  refine ⟨h1, h2, ?_⟩
  rw [root, h1, h2, show (2500 : ℝ) = 50 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact h.fix (mem3 500 (-1) (by norm_num) (by norm_num) (by norm_num))

/-- Step 1: the difference is `0`. -/
theorem subtract_fifty {rd : ℝ → ℝ} (h : IsRounding 10 3 rd) : subtractWay rd 50 = 0 := by
  rw [subtractWay, (root_fifty h).2.2, sub_self]
  exact h.fix (Or.inl rfl)

/-- Step 2: the calculation gives `50 + 50 = 100` and `1 / 100 = 0.01`. -/
theorem divide_fifty {rd : ℝ → ℝ} (h : IsRounding 10 3 rd) : divideWay rd 50 = 0.01 := by
  have h1 : rd (50 + 50) = 100 := by
    rw [show (50 + 50 : ℝ) = 100 by norm_num]
    exact h.fix (mem3 100 0 (by norm_num) (by norm_num) (by norm_num))
  rw [divideWay, (root_fifty h).2.2, h1]
  rw [show (1 / 100 : ℝ) = 0.01 by norm_num]
  exact h.fix (mem3 100 (-4) (by norm_num) (by norm_num) (by norm_num))

section
variable {b : ℝ}

theorem root_sq (hb : 1 < b) : √(b ^ 2 - 1) ^ 2 = b ^ 2 - 1 := Real.sq_sqrt (by nlinarith)

theorem root_pos (hb : 1 < b) : 0 < √(b ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)

/-- Step 2: the product of the two zeros is `1`. -/
theorem product (hb : 1 < b) : (b - √(b ^ 2 - 1)) * (b + √(b ^ 2 - 1)) = 1 := by
  have := root_sq hb
  calc (b - √(b ^ 2 - 1)) * (b + √(b ^ 2 - 1)) = b ^ 2 - √(b ^ 2 - 1) ^ 2 := by ring
    _ = 1 := by rw [this]; ring

/-- Step 2: the other formula. -/
theorem formula (hb : 1 < b) : b - √(b ^ 2 - 1) = 1 / (b + √(b ^ 2 - 1)) :=
  eq_one_div_of_mul_eq_one_left (product hb)

theorem small_pos (hb : 1 < b) : 0 < b - √(b ^ 2 - 1) := by
  rw [formula hb]; have := root_pos hb; positivity

/-- Step 3: the relative error of the difference. -/
theorem error_subtract (δ : ℝ) :
    ((b - √(b ^ 2 - 1) * (1 + δ)) - (b - √(b ^ 2 - 1))) / (b - √(b ^ 2 - 1))
      = -δ * (√(b ^ 2 - 1) / (b - √(b ^ 2 - 1))) := by
  have h : b - √(b ^ 2 - 1) * (1 + δ) = (b - √(b ^ 2 - 1)) - δ * √(b ^ 2 - 1) := by ring
  rw [h]; ring

/-- Step 3: the relative error of the other formula. -/
theorem error_divide (hb : 1 < b) {δ : ℝ} (hδ : |δ| < 1) :
    ∃ δ' : ℝ, 1 / (b + √(b ^ 2 - 1) * (1 + δ)) = (b - √(b ^ 2 - 1)) * (1 + δ') ∧
      |δ'| ≤ |δ| / (1 - |δ|) := by
  have hz := root_pos hb
  have hzb : √(b ^ 2 - 1) ≤ b := by linarith [small_pos hb]
  have hf := formula hb
  set z := √(b ^ 2 - 1)
  have hl := (abs_lt.1 hδ).1
  -- `b + w ≥ z + w = z (2 + δ) ≥ z (1 - |δ|)`
  have h1 : z * (1 - |δ|) ≤ b + z * (1 + δ) := by
    have : z * (1 - |δ|) ≤ z * (2 + δ) := by
      gcongr; linarith [neg_abs_le δ]
    linarith
  have h0 : 0 < z * (1 - |δ|) := mul_pos hz (by linarith)
  have hw : 0 < b + z * (1 + δ) := by linarith
  have hbz : 0 < b + z := by linarith
  refine ⟨(b + z) / (b + z * (1 + δ)) - 1, ?_, ?_⟩
  · rw [hf]; field_simp; ring
  · have h2 : (b + z) / (b + z * (1 + δ)) - 1 = -δ * z / (b + z * (1 + δ)) := by
      field_simp; ring
    rw [h2, abs_div, abs_mul, abs_neg, abs_of_pos hz, abs_of_pos hw]
    calc |δ| * z / (b + z * (1 + δ)) ≤ |δ| * z / (z * (1 - |δ|)) := by gcongr
      _ = |δ| / (1 - |δ|) := by
        rw [mul_comm |δ| z, mul_div_mul_left _ _ hz.ne']
end

/-- Step 3: for `b = 50` the factor `z / x₁ = z (b + z)` lies between `4998` and `4999`. The exact
value of `x₁` is `0.010001…` -/
theorem factor_fifty :
    √((50 : ℝ) ^ 2 - 1) / (50 - √((50 : ℝ) ^ 2 - 1))
        = √((50 : ℝ) ^ 2 - 1) * (50 + √((50 : ℝ) ^ 2 - 1)) ∧
      4998 < √((50 : ℝ) ^ 2 - 1) / (50 - √((50 : ℝ) ^ 2 - 1)) ∧
      √((50 : ℝ) ^ 2 - 1) / (50 - √((50 : ℝ) ^ 2 - 1)) < 4999 ∧
      0.010001 < 50 - √((50 : ℝ) ^ 2 - 1) ∧ 50 - √((50 : ℝ) ^ 2 - 1) < 0.010002 := by
  have hb : (1 : ℝ) < 50 := by norm_num
  have h1 : √((50 : ℝ) ^ 2 - 1) / (50 - √((50 : ℝ) ^ 2 - 1))
      = √((50 : ℝ) ^ 2 - 1) * (50 + √((50 : ℝ) ^ 2 - 1)) := by
    rw [formula hb, div_div_eq_mul_div, div_one]
  have l : (49.989998 : ℝ) < √((50 : ℝ) ^ 2 - 1) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have r : √((50 : ℝ) ^ 2 - 1) < 49.989999 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have h2 : √((50 : ℝ) ^ 2 - 1) * (50 + √((50 : ℝ) ^ 2 - 1))
      = 50 * √((50 : ℝ) ^ 2 - 1) + (50 ^ 2 - 1) := by rw [mul_add, ← sq, root_sq hb]; ring
  refine ⟨h1, ?_, ?_, by linarith, by linarith⟩ <;> rw [h1, h2] <;>
    generalize √((50 : ℝ) ^ 2 - 1) = z at l r ⊢ <;> norm_num at l r ⊢ <;> linarith

/-- Certifies `x.lin.numeric.cancellation.solution`. -/
theorem cancellation :
    (∀ rd : ℝ → ℝ, IsRounding 10 3 rd → subtractWay rd 50 = 0 ∧ divideWay rd 50 = 0.01) ∧
    (∀ b : ℝ, 1 < b → b - √(b ^ 2 - 1) = 1 / (b + √(b ^ 2 - 1))) ∧
    (∀ b δ : ℝ, 1 < b → |δ| < 1 →
      ((b - √(b ^ 2 - 1) * (1 + δ)) - (b - √(b ^ 2 - 1))) / (b - √(b ^ 2 - 1))
        = -δ * (√(b ^ 2 - 1) / (b - √(b ^ 2 - 1))) ∧
      |(1 / (b + √(b ^ 2 - 1) * (1 + δ)) - (b - √(b ^ 2 - 1))) / (b - √(b ^ 2 - 1))|
        ≤ |δ| / (1 - |δ|)) ∧
    4998 < √((50 : ℝ) ^ 2 - 1) / (50 - √((50 : ℝ) ^ 2 - 1)) ∧
    √((50 : ℝ) ^ 2 - 1) / (50 - √((50 : ℝ) ^ 2 - 1)) < 4999 := by
  refine ⟨fun rd h => ⟨subtract_fifty h, divide_fifty h⟩, fun b hb => formula hb,
    fun b δ hb hδ => ⟨error_subtract δ, ?_⟩, factor_fifty.2.1, factor_fifty.2.2.1⟩
  obtain ⟨δ', h1, h2⟩ := error_divide hb hδ
  have h0 := small_pos hb
  rw [h1, show (b - √(b ^ 2 - 1)) * (1 + δ') - (b - √(b ^ 2 - 1))
    = (b - √(b ^ 2 - 1)) * δ' by ring, mul_div_cancel_left₀ _ h0.ne']
  exact h2

end Arche.Lessons.Next.C4Numeric.Cancellation

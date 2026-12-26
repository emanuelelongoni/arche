import Arche.Lessons.Next.C4Numeric.Digits
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
`lin.numeric.eg-small-pivot`: with three decimal digits, the equations `0.0001 x + y = 1` and
`x + y = 2` give `x = 0` or `x = 1`, according to which is used first.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.C4Numeric.SmallPivot

open Arche.Lessons.Next.C4Numeric.Digits
open scoped Matrix.Norms.L2Operator

/-- What elimination calculates for two equations: the factor `l`, the new coefficient `u` of `y`,
the new right side `c`, and the solution. -/
structure Out where
  l : ℝ
  u : ℝ
  c : ℝ
  y : ℝ
  x : ℝ

/-- Elimination for `a₁₁ x + a₁₂ y = b₁`, `a₂₁ x + a₂₂ y = b₂`: subtract `l = a₂₁ / a₁₁` times the
first equation from the second, then solve from below. Each operation is rounded by `rd`. -/
noncomputable def solve (rd : ℝ → ℝ) (a₁₁ a₁₂ a₂₁ a₂₂ b₁ b₂ : ℝ) : Out :=
  let l := rd (a₂₁ / a₁₁)
  let u := rd (a₂₂ - rd (l * a₁₂))
  let c := rd (b₂ - rd (l * b₁))
  let y := rd (c / u)
  ⟨l, u, c, y, rd (rd (b₁ - rd (a₁₂ * y)) / a₁₁)⟩

/-- The exact answer. -/
theorem exact_answer (x y : ℝ) :
    (0.0001 * x + y = 1 ∧ x + y = 2) ↔ x = 10000 / 9999 ∧ y = 9998 / 9999 := by
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- `9999` and `9998` are rounded to `10000`. -/
theorem round_large {x : ℝ} (h1 : 9998 ≤ x) (h2 : x ≤ 9999) (z : ℝ) :
    Nearest 10 3 x z ↔ z = 10000 :=
  near3 1000 1 (mem3 100 2 (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num; linarith) (by rw [abs_lt]; constructor <;> norm_num <;> linarith) z

/-- `0.9999` and `0.9998` are rounded to `1.00`. -/
theorem round_one {x : ℝ} (h1 : 0.9998 ≤ x) (h2 : x ≤ 0.9999) (z : ℝ) :
    Nearest 10 3 x z ↔ z = 1 :=
  near3 1000 (-3) (mem3 100 (-2) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num) (by norm_num at *; linarith)
    (by rw [abs_lt]; constructor <;> norm_num at * <;> linarith) z

section
variable {rd : ℝ → ℝ}

theorem rd_large (h : IsRounding 10 3 rd) {x : ℝ} (h1 : -9999 ≤ x) (h2 : x ≤ -9998) :
    rd x = -10000 := by
  have := (round_large (by linarith) (by linarith) _).1 (h x).neg
  linarith

theorem rd_one (h : IsRounding 10 3 rd) : rd 1 = 1 :=
  h.fix (mem3 100 (-2) (by norm_num) (by norm_num) (by norm_num))

/-- With the first equation as it stands: the coefficient `1 - 10000 = -9999` and the right side
`2 - 10000 = -9998` are both rounded to `-10000`, so `y = 1` and `x = 0`. -/
theorem as_it_stands (h : IsRounding 10 3 rd) :
    solve rd 0.0001 1 1 1 1 2 = ⟨10000, -10000, -10000, 1, 0⟩ := by
  have e0 : rd 0 = 0 := h.fix (Or.inl rfl)
  have e1 : rd 10000 = 10000 :=
    h.fix (mem3 100 2 (by norm_num) (by norm_num) (by norm_num))
  have e2 : rd (1 - 10000) = -10000 := rd_large h (by norm_num) (by norm_num)
  have e3 : rd (2 - 10000) = -10000 := rd_large h (by norm_num) (by norm_num)
  have e4 : (1 / 0.0001 : ℝ) = 10000 := by norm_num
  have e5 : (-10000 / -10000 : ℝ) = 1 := by norm_num
  simp only [solve, e4, e1, mul_one, e2, e3, e5, rd_one h, sub_self, e0, zero_div]

/-- With the equations exchanged: the coefficient `0.9999` and the right side `0.9998` are both
rounded to `1.00`, so `y = 1` and `x = 2 - 1 = 1`. -/
theorem exchanged (h : IsRounding 10 3 rd) :
    solve rd 1 1 0.0001 1 2 1 = ⟨0.0001, 1, 1, 1, 1⟩ := by
  have e1 : rd 0.0001 = 0.0001 :=
    h.fix (mem3 100 (-6) (by norm_num) (by norm_num) (by norm_num))
  have e2 : rd (0.0001 * 2) = 0.0001 * 2 :=
    h.fix (mem3 200 (-6) (by norm_num) (by norm_num) (by norm_num))
  have e3 : rd (1 - 0.0001) = 1 :=
    (round_one (by norm_num) (by norm_num) _).1 (h _)
  have e4 : rd (1 - 0.0001 * 2) = 1 :=
    (round_one (by norm_num) (by norm_num) _).1 (h _)
  have e5 : (2 - 1 : ℝ) = 1 := by norm_num
  simp only [solve, div_one, e1, mul_one, e2, e3, e4, rd_one h, e5]
end

/-- What was lost: the calculated factors belong to a matrix with `0` in the lower right corner. -/
theorem lost : (!![1, 0; 10000, 1] * !![0.0001, 1; 0, -10000] : Matrix (Fin 2) (Fin 2) ℝ)
      = !![0.0001, 1; 1, 0] ∧
    (!![0.0001, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ≠ !![0.0001, 1; 1, 1] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    simpa using congrFun (congrFun h 1) 1

/-! ### The condition number -/

theorem norm_le_of {a b c d C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x y : ℝ, (a * x + b * y) ^ 2 + (c * x + d * y) ^ 2 ≤ C ^ 2 * (x ^ 2 + y ^ 2)) :
    ‖(!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simpa [Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct] using h (v 0) (v 1)

theorem le_norm_of {a b c d C : ℝ} (x y : ℝ) (hxy : 0 < x ^ 2 + y ^ 2)
    (h : C ^ 2 * (x ^ 2 + y ^ 2) ≤ (a * x + b * y) ^ 2 + (c * x + d * y) ^ 2) :
    C ≤ ‖(!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ)‖ := by
  have h1 := Matrix.l2_opNorm_mulVec (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ)
    (WithLp.toLp 2 ![x, y])
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h2
  simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct] at h2
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  exact le_of_mul_le_mul_right (h.trans h2) hxy

theorem inverse : (!![0.0001, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
    = !![-(1 / 0.9999), 1 / 0.9999; 1 / 0.9999, -(0.0001 / 0.9999)] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix is easy: its condition number `‖A‖ ‖A⁻¹‖` is about `2.6`. -/
theorem condition :
    2.617 < ‖(!![0.0001, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)‖
        * ‖(!![0.0001, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹‖ ∧
      ‖(!![0.0001, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)‖
        * ‖(!![0.0001, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹‖ < 2.619 := by
  rw [inverse]
  have l1 : 1.618 ≤ ‖(!![0.0001, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)‖ :=
    le_norm_of 0.618 1 (by norm_num) (by norm_num)
  have u1 : ‖(!![0.0001, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1.6181 :=
    norm_le_of (by norm_num) fun x y => by
      nlinarith [sq_nonneg (1.6182 * x - 1.0001 * y), sq_nonneg x, sq_nonneg y]
  have l2 : 1.618 ≤ ‖(!![-(1 / 0.9999), 1 / 0.9999; 1 / 0.9999, -(0.0001 / 0.9999)] :
      Matrix (Fin 2) (Fin 2) ℝ)‖ :=
    le_norm_of 1 (-0.618) (by norm_num) (by norm_num)
  have u2 : ‖(!![-(1 / 0.9999), 1 / 0.9999; 1 / 0.9999, -(0.0001 / 0.9999)] :
      Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1.6183 :=
    norm_le_of (by norm_num) fun x y => by
      norm_num
      nlinarith [sq_nonneg (1.6183 * y + 1.0001 * x), sq_nonneg x, sq_nonneg y]
  constructor
  · calc (2.617 : ℝ) < 1.618 * 1.618 := by norm_num
      _ ≤ _ := by gcongr
  · calc _ ≤ (1.6181 : ℝ) * 1.6183 := by gcongr
      _ < 2.619 := by norm_num

/-- Certifies `lin.numeric.eg-small-pivot`. -/
theorem smallPivot :
    (∀ x y : ℝ, (0.0001 * x + y = 1 ∧ x + y = 2) ↔ x = 10000 / 9999 ∧ y = 9998 / 9999) ∧
    (2.617 < ‖(!![0.0001, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)‖
        * ‖(!![0.0001, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹‖ ∧
      ‖(!![0.0001, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)‖
        * ‖(!![0.0001, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹‖ < 2.619) ∧
    (∀ rd : ℝ → ℝ, IsRounding 10 3 rd →
      solve rd 0.0001 1 1 1 1 2 = ⟨10000, -10000, -10000, 1, 0⟩ ∧
      solve rd 1 1 0.0001 1 2 1 = ⟨0.0001, 1, 1, 1, 1⟩) ∧
    ((!![1, 0; 10000, 1] * !![0.0001, 1; 0, -10000] : Matrix (Fin 2) (Fin 2) ℝ)
      = !![0.0001, 1; 1, 0] ∧
    (!![0.0001, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ≠ !![0.0001, 1; 1, 1]) :=
  ⟨exact_answer, condition, fun _ h => ⟨as_it_stands h, exchanged h⟩, lost⟩

end Arche.Lessons.Next.C4Numeric.SmallPivot

import Arche.Lessons.First.W5Operators.Exponential
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The exponential of a sum is not always the product

Certificate for `ana.operators.false-exponential.witness`. The claim is stated for matrices, with
Mathlib's `NormedSpace.exp`, which is the sum of the series `∑ Aᵏ/k!`; sums of matrices converge
entry by entry. `exp_toMap` shows that it is the certified exponential of `Exponential.lean` for
the linear map of the matrix on the Euclidean plane, and the rule for commuting matrices is taken
from there. Mathlib's theorems on the exponential of a sum are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W5Operators.FalseExponential

open Finset
open scoped Nat

/-- The real `2` by `2` matrices. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- The claim `ana.operators.false-exponential`. -/
def Claim : Prop := ∀ A B : Mat,
  NormedSpace.exp (A + B) = NormedSpace.exp A * NormedSpace.exp B

/-- The exponential of a matrix is the sum of its series. -/
theorem exp_series (A : Mat) : NormedSpace.exp A = ∑' k : ℕ, ((k ! : ℝ)⁻¹) • A ^ k := by
  rw [NormedSpace.exp_eq_tsum ℝ]

/-- If `A² = 0`, all terms of the series after the second are zero, so `exp(A) = 1 + A`. -/
theorem exp_of_sq_zero {A : Mat} (h : A ^ 2 = 0) : NormedSpace.exp A = 1 + A := by
  rw [exp_series, tsum_eq_sum (s := range 2) fun k hk => ?_]
  · simp [sum_range_succ]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 fun h' => hk (mem_range.2 h'))
    rw [pow_add, h, zero_mul, smul_zero]

/-- The first shear. -/
def A : Mat := !![0, 1; 0, 0]

/-- The shear in the other direction. -/
def B : Mat := !![0, 0; 1, 0]

theorem A_sq : A ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A, pow_two]

theorem B_sq : B ^ 2 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [B, pow_two]

theorem exp_A : NormedSpace.exp A = 1 + A := exp_of_sq_zero A_sq
theorem exp_B : NormedSpace.exp B = 1 + B := exp_of_sq_zero B_sq

/-- The product in one order. -/
theorem exp_A_mul_exp_B : NormedSpace.exp A * NormedSpace.exp B = !![2, 1; 1, 1] := by
  rw [exp_A, exp_B]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two]

/-- The product in the other order. -/
theorem exp_B_mul_exp_A : NormedSpace.exp B * NormedSpace.exp A = !![1, 1; 1, 2] := by
  rw [exp_A, exp_B]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_two]

/-- **`ana.operators.false-exponential.witness`.** The claim is false. If it held, both products
would be `exp(A+B) = exp(B+A)`, but their first entries are `2` and `1`. -/
theorem witness : ¬ Claim := by
  intro h
  have e : NormedSpace.exp A * NormedSpace.exp B = NormedSpace.exp B * NormedSpace.exp A := by
    rw [← h A B, ← h B A, add_comm]
  rw [exp_A_mul_exp_B, exp_B_mul_exp_A] at e
  have := congrFun (congrFun e 0) 0
  norm_num at this

/-! ### Where the argument breaks -/

/-- `(A+B)² = AB + BA = 1`, while `2AB` has the entries `2, 0, 0, 0`, so the two are different. -/
theorem break_point : (A + B) ^ 2 = A * B + B * A ∧ A * B + B * A = 1 ∧
    (2 : ℝ) • (A * B) = !![2, 0; 0, 0] ∧ (A + B) ^ 2 ≠ (2 : ℝ) • (A * B) := by
  have h1 : (A + B) ^ 2 = A * B + B * A := by
    have ha := A_sq
    have hb := B_sq
    rw [pow_two] at ha hb ⊢
    rw [add_mul, mul_add, mul_add, ha, hb, zero_add, add_zero]
  have h2 : A * B + B * A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  have h3 : (2 : ℝ) • (A * B) = !![2, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  refine ⟨h1, h2, h3, fun e => ?_⟩
  rw [h1, h2, h3] at e
  have := congrFun (congrFun e 1) 1
  norm_num at this

/-! ### What is true -/

/-- The bounded linear map of a matrix on the Euclidean plane. -/
noncomputable def toMap : Mat ≃⋆ₐ[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)

/-- The exponential of the matrix belongs to the certified exponential of the linear map. -/
theorem exp_toMap (C : Mat) : toMap (NormedSpace.exp C) = Exponential.exp (toMap C) := by
  let L := toMap.toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv
  have hL : ∀ X, L X = toMap X := fun _ => rfl
  rw [exp_series, ← hL, L.map_tsum, Exponential.exp]
  refine tsum_congr fun k => ?_
  rw [hL, map_smul, map_pow, Exponential.term]

/-- The rule holds if the two matrices commute. -/
theorem exp_add_of_commute {C D : Mat} (h : C * D = D * C) :
    NormedSpace.exp (C + D) = NormedSpace.exp C * NormedSpace.exp D := by
  refine EquivLike.injective toMap ?_
  rw [map_mul, exp_toMap, exp_toMap, exp_toMap, map_add]
  exact Exponential.exp_add (by rw [← map_mul, h, map_mul])

/-- In particular `exp(sC) exp(tC) = exp((s+t)C)` for all real `s` and `t`. -/
theorem exp_smul_mul_exp_smul (C : Mat) (s t : ℝ) :
    NormedSpace.exp (s • C) * NormedSpace.exp (t • C) = NormedSpace.exp ((s + t) • C) := by
  rw [add_smul, exp_add_of_commute]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm s t]

end Arche.Lessons.First.W5Operators.FalseExponential

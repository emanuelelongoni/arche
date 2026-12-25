import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace Arche.Developments.AtMostThree.Claim3

/-!
Certificate for the claim `m3` of `dev.lin.nearest.length.at-most-three`, stated in the problem
"Matrices with a length".
-/

open Matrix

variable {n : ℕ}

/-- The sum of the squares of all entries. -/
def sq (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- The length of a matrix: the root of the sum of the squares of the entries. -/
noncomputable def len (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := √(sq A)

theorem sq_nonneg' (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ sq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `tr(BᵀA)` is the sum of all products of entries at equal places. -/
theorem trace_eq (A B : Matrix (Fin n) (Fin n) ℝ) :
    (Bᵀ * A).trace = ∑ i, ∑ j, A i j * B i j := by
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The squared length of `A - tI`. -/
theorem sq_sub (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    sq (A - t • (1 : Matrix (Fin n) (Fin n) ℝ)) = sq A - 2 * t * A.trace + n * t ^ 2 := by
  have h : ∀ i j, (A - t • (1 : Matrix (Fin n) (Fin n) ℝ)) i j ^ 2 =
      A i j ^ 2 - (if i = j then 2 * t * A i j else 0) + (if i = j then t ^ 2 else 0) := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
      ring
    · simp [hij]
  simp only [sq, h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, trace, diag_apply, Finset.mul_sum]
  simp

/-- A matrix whose squares have the sum 0 is 0. -/
theorem eq_zero_of_sq {A : Matrix (Fin n) (Fin n) ℝ} (h : sq A = 0) : A = 0 := by
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)).1 h i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    fun j _ => sq_nonneg (A i j)).1 h1 j (Finset.mem_univ j)
  exact pow_eq_zero_iff two_ne_zero |>.1 h2

/-- What is missing to equality in the bound for the trace is a sum of squares. -/
theorem gap (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    n * sq A - A.trace ^ 2 =
      n * sq (A - (A.trace / n) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [sq_sub]
  field_simp
  ring

/-- The squared length of a product. -/
theorem sq_mul_le (A B : Matrix (Fin n) (Fin n) ℝ) : sq (A * B) ≤ sq A * sq B := by
  have hB : sq B = ∑ j, ∑ k, B k j ^ 2 := Finset.sum_comm
  rw [hB, sq, sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The claim `m3`. -/
theorem certificate (hn : 1 ≤ n) :
    -- `tr(BᵀA)` is the sum of all products of entries at equal places
    (∀ A B : Matrix (Fin n) (Fin n) ℝ, (Bᵀ * A).trace = ∑ i, ∑ j, A i j * B i j) ∧
    -- `len` is the length that belongs to this product
    (∀ A : Matrix (Fin n) (Fin n) ℝ, len A = √(∑ i, ∑ j, A i j ^ 2) ∧
      len A ^ 2 = (Aᵀ * A).trace) ∧
    -- the bound for the trace, and when it is an equality
    (∀ A : Matrix (Fin n) (Fin n) ℝ, |A.trace| ≤ √n * len A) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℝ, |A.trace| = √n * len A ↔
      ∃ c : ℝ, A = c • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
    -- the length of a product
    (∀ A B : Matrix (Fin n) (Fin n) ℝ, len (A * B) ≤ len A * len B) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : ∀ A : Matrix (Fin n) (Fin n) ℝ, √n * len A = √(n * sq A) := fun A =>
    (Real.sqrt_mul hn0.le _).symm
  refine ⟨trace_eq, fun A => ⟨rfl, ?_⟩, fun A => ?_, fun A => ?_, fun A B => ?_⟩
  · rw [len, Real.sq_sqrt (sq_nonneg' A), trace_eq]
    simp only [sq, pow_two]
  · rw [hr]
    refine Real.abs_le_sqrt ?_
    have := gap hn A
    have := mul_nonneg hn0.le (sq_nonneg' (A - (A.trace / n) • (1 : Matrix (Fin n) (Fin n) ℝ)))
    linarith
  · rw [hr]
    constructor
    · intro h
      have h2 : A.trace ^ 2 = n * sq A := by
        rw [← sq_abs, h, Real.sq_sqrt (mul_nonneg hn0.le (sq_nonneg' A))]
      have hg := gap hn A
      rw [h2, sub_self] at hg
      have h0 := (mul_eq_zero.1 hg.symm).resolve_left hn0.ne'
      exact ⟨A.trace / n, sub_eq_zero.1 (eq_zero_of_sq h0)⟩
    · rintro ⟨c, rfl⟩
      have h1 := sq_sub (c • (1 : Matrix (Fin n) (Fin n) ℝ)) c
      have h2 : (c • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = n * c := by
        simp [trace_smul, mul_comm]
      have h3 : sq (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by simp [sq]
      rw [sub_self, h3, h2] at h1
      rw [h2, ← Real.sqrt_sq_eq_abs]
      congr 1
      linear_combination (n : ℝ) * h1
  · rw [len, len, len, ← Real.sqrt_mul (sq_nonneg' A)]
    exact Real.sqrt_le_sqrt (sq_mul_le A B)

end Arche.Developments.AtMostThree.Claim3

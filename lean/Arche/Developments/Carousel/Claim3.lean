import Arche.Lessons.First.W5Operators.Exponential

set_option autoImplicit false

/-!
Certificate for the claim `m3` of `dev.ana.operators.exponential.carousel`: the first part of the
exercise "Three tools".

`exp A` is the sum of the series `∑ Aᵏ/k!`. The product rule, with the table added by rows and by
diagonals, is proved in the certificate of the atom `ana.operators.exponential`.
-/

namespace Arche.Developments.Carousel.Claim3

open Finset
open scoped Nat
open Arche.Lessons.First.W5Operators.Exponential

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The table: in row `j` and column `k` it has `AʲBᵏ/(j!k!)`. -/
noncomputable def table (A B : V →L[𝕜] V) (p : ℕ × ℕ) : V →L[𝕜] V :=
  ((p.1 ! * p.2 ! : 𝕜)⁻¹) • (A ^ p.1 * B ^ p.2)

theorem table_eq (A B : V →L[𝕜] V) (p : ℕ × ℕ) : table A B p = term A p.1 * term B p.2 := by
  rw [table, term, term, smul_mul_smul_comm, mul_inv]

variable [CompleteSpace V]

/-- The table converges, in every order, to `e^A e^B`. -/
theorem hasSum_table (A B : V →L[𝕜] V) : HasSum (table A B) (exp A * exp B) := by
  have hs : Summable (table A B) := by
    refine Summable.of_norm (summable_of_sum_le (c := Real.exp ‖A‖ * Real.exp ‖B‖)
      (fun _ => norm_nonneg _) fun F => ?_)
    simpa only [table_eq] using finite_part_le A B F
  have rows := hs.hasSum.prod_fiberwise fun j => by
    simpa only [table_eq] using (hasSum_exp B).mul_left (term A j)
  rw [rows.unique ((hasSum_exp A).mul_right (exp B)) |>.symm]
  exact hs.hasSum

/-- The claim `m3`. -/
theorem certificate (A B : V →L[𝕜] V) :
    -- every finite part of the table has a sum of lengths of at most `e^‖A‖ e^‖B‖`
    (∀ F : Finset (ℕ × ℕ), ∑ p ∈ F, ‖table A B p‖ ≤ Real.exp ‖A‖ * Real.exp ‖B‖) ∧
    -- in every order the table has the sum `e^A e^B`
    HasSum (table A B) (exp A * exp B) ∧
    -- by rows
    ((∀ j, HasSum (fun k => table A B (j, k)) (((j ! : 𝕜)⁻¹ • A ^ j) * exp B)) ∧
      HasSum (fun j => ((j ! : 𝕜)⁻¹ • A ^ j) * exp B) (exp A * exp B)) ∧
    -- by diagonals, if `AB = BA`
    (A * B = B * A →
      (∀ n, ∑ p ∈ antidiagonal n, table A B p = (n ! : 𝕜)⁻¹ • (A + B) ^ n) ∧
      HasSum (fun n => ∑ p ∈ antidiagonal n, table A B p) (exp (A + B)) ∧
      exp (A + B) = exp A * exp B) ∧
    -- `e^(-A)` is the inverse of `e^A`
    (exp (0 : V →L[𝕜] V) = 1 ∧ exp A * exp (-A) = 1 ∧ exp (-A) * exp A = 1) ∧
    -- the length of `e^A`
    ‖exp A‖ ≤ Real.exp ‖A‖ := by
  refine ⟨fun F => ?_, hasSum_table A B, ⟨fun j => ?_, (hasSum_exp A).mul_right (exp B)⟩,
    fun h => ?_, ⟨exp_zero, exp_mul_exp_neg A, exp_neg_mul_exp A⟩, norm_exp_le A⟩
  · simpa only [table_eq] using finite_part_le A B F
  · simp only [table_eq]
    exact (hasSum_exp B).mul_left (term A j)
  · have d : ∀ n, ∑ p ∈ antidiagonal n, table A B p = (n ! : 𝕜)⁻¹ • (A + B) ^ n := fun n => by
      simp only [table_eq]
      exact diagonal h n
    exact ⟨d, by simp only [d]; exact hasSum_exp (A + B), exp_add h⟩

end Arche.Developments.Carousel.Claim3

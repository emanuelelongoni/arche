import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Arche.Developments.FourZeros.Claim2

open Polynomial

/-!
Certificate for the claim `m2` of `dev.lin.annihilate.own.four-zeros`, stated in the section
"What one can do with it".
-/

/-- By the Cayley–Hamilton theorem a matrix with characteristic polynomial `(t - 2)(t - 3)`
satisfies `A² = 5A - 6I`. -/
theorem sq_eq {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.charpoly = (X - C 2) * (X - C 3)) :
    A * A = (5 : ℝ) • A - (6 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have h0 := Matrix.aeval_self_charpoly A
  rw [h] at h0
  simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h0
  rw [← sub_eq_zero, ← h0]
  module

/-- If a real 2 by 2 matrix `A` has the characteristic polynomial `(t - 2)(t - 3)`, then
`A^m = (3^m - 2^m) A + (3 · 2^m - 2 · 3^m) I` for every `m ≥ 0`. -/
theorem certificate (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A.charpoly = (X - C 2) * (X - C 3))
    (m : ℕ) :
    A ^ m = ((3 : ℝ) ^ m - 2 ^ m) • A +
      (3 * (2 : ℝ) ^ m - 2 * 3 ^ m) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ, ih, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, sq_eq h, pow_succ, pow_succ]
    module

end Arche.Developments.FourZeros.Claim2

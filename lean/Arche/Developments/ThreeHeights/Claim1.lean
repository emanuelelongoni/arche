import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.ComputeDegree

set_option autoImplicit false

namespace Arche.Developments.ThreeHeights.Claim1

/-!
Certificate for the claim `m1` of `dev.lin.dual.basis.three-heights`: Simpson's rule on the
interval from 0 to 1, its bonus in degree 3 and its failure in degree 4.
-/

open Polynomial

/-- The integral from 0 to 1 of a polynomial of degree less than `n`, from its coefficients. -/
theorem integral_eq_sum {n : ℕ} {p : ℝ[X]} (hp : p.natDegree < n) :
    ∫ x in (0 : ℝ)..1, p.eval x = ∑ i ∈ Finset.range n, p.coeff i / (i + 1) := by
  simp_rw [eval_eq_sum_range' hp]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (by fun_prop : Continuous fun x : ℝ => p.coeff i * x ^ i).intervalIntegrable 0 1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp [div_eq_mul_inv]

/-- The number that Simpson's rule makes from the heights at 0, 1/2 and 1. -/
noncomputable def simpson (p : ℝ[X]) : ℝ := (p.eval 0 + 4 * p.eval (1 / 2) + p.eval 1) / 6

/-- The polynomial `x (x - 1/2) (x - 1)`. -/
noncomputable def q : ℝ[X] := X * (X - C (1 / 2)) * (X - 1)

/-- Simpson's rule gives the integral up to degree 3. -/
theorem integral_eq_simpson {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    ∫ x in (0 : ℝ)..1, p.eval x = simpson p := by
  have h : p.natDegree < 4 := by omega
  rw [integral_eq_sum h, simpson]
  simp only [eval_eq_sum_range' h, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

/-- The claim `m1`. -/
theorem certificate :
    -- Simpson's rule is right for every real polynomial of degree at most 3
    (∀ p : ℝ[X], p.natDegree ≤ 3 →
      ∫ x in (0 : ℝ)..1, p.eval x = (p.eval 0 + 4 * p.eval (1 / 2) + p.eval 1) / 6) ∧
    -- for `x^4` it gives 5/24, and the integral is 1/5
    (((X ^ 4 : ℝ[X]).eval 0 + 4 * (X ^ 4 : ℝ[X]).eval (1 / 2) + (X ^ 4 : ℝ[X]).eval 1) / 6
        = 5 / 24 ∧
      ∫ x in (0 : ℝ)..1, (X ^ 4 : ℝ[X]).eval x = 1 / 5) ∧
    -- the polynomial `q` is turned into its negative by `x ↦ 1 - x`, and its integral is 0
    (∀ x : ℝ, q.eval x = x * (x - 1 / 2) * (x - 1)) ∧
    (∀ x : ℝ, q.eval (1 - x) = -q.eval x) ∧
    ∫ x in (0 : ℝ)..1, q.eval x = 0 := by
  have hq : ∀ x : ℝ, q.eval x = x * (x - 1 / 2) * (x - 1) := fun x => by simp [q]
  refine ⟨fun p hp => integral_eq_simpson hp, ⟨?_, ?_⟩, hq, fun x => ?_, ?_⟩
  · simp only [eval_pow, eval_X]
    norm_num
  · simp only [eval_pow, eval_X, integral_pow]
    norm_num
  · rw [hq, hq]
    ring
  · have hd : q.natDegree ≤ 3 := by
      unfold q
      compute_degree
    rw [integral_eq_simpson hd, simpson, hq, hq, hq]
    norm_num

end Arche.Developments.ThreeHeights.Claim1

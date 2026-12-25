import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.ComputeDegree

set_option autoImplicit false

namespace Arche.Developments.ThreeHeights.Claim2

/-!
Certificate for the claim `m2` of `dev.lin.dual.basis.three-heights`: the integral from the heights
at 0, 1/4 and 1, with one negative weight.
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

/-- The rule for the places 0, 1/4 and 1, up to degree 2. -/
theorem integral_eq_rule {p : ℝ[X]} (hp : p.natDegree ≤ 2) :
    ∫ x in (0 : ℝ)..1, p.eval x =
      -(1 / 6) * p.eval 0 + 8 / 9 * p.eval (1 / 4) + 5 / 18 * p.eval 1 := by
  have h : p.natDegree < 3 := by omega
  rw [integral_eq_sum h]
  simp only [eval_eq_sum_range' h, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

/-- The polynomial `(1 - 4x)(1 - x)`, with the heights 1, 0, 0 at 0, 1/4, 1. -/
noncomputable def first : ℝ[X] := (1 - C 4 * X) * (1 - X)

/-- The claim `m2`. -/
theorem certificate :
    -- the rule is right for every real polynomial of degree at most 2
    (∀ p : ℝ[X], p.natDegree ≤ 2 → ∫ x in (0 : ℝ)..1, p.eval x =
      -(1 / 6) * p.eval 0 + 8 / 9 * p.eval (1 / 4) + 5 / 18 * p.eval 1) ∧
    -- no other three weights do this
    (∀ w₁ w₂ w₃ : ℝ, (∀ p : ℝ[X], p.natDegree ≤ 2 → ∫ x in (0 : ℝ)..1, p.eval x =
        w₁ * p.eval 0 + w₂ * p.eval (1 / 4) + w₃ * p.eval 1) →
      w₁ = -(1 / 6) ∧ w₂ = 8 / 9 ∧ w₃ = 5 / 18) ∧
    -- there is exactly one polynomial of degree at most 2 with the heights 1, 0, 0
    (∃! p : ℝ[X], p.natDegree ≤ 2 ∧ p.eval 0 = 1 ∧ p.eval (1 / 4) = 0 ∧ p.eval 1 = 0) ∧
    -- and its integral is -1/6
    (∀ p : ℝ[X], p.natDegree ≤ 2 → p.eval 0 = 1 → p.eval (1 / 4) = 0 → p.eval 1 = 0 →
      ∫ x in (0 : ℝ)..1, p.eval x = -(1 / 6)) := by
  refine ⟨fun p => integral_eq_rule, fun w₁ w₂ w₃ h => ?_, ⟨first, ⟨?_, ?_, ?_, ?_⟩, ?_⟩,
    fun p hp h0 h1 h2 => ?_⟩
  · have e0 := h 1 (by simp)
    have e1 := h X (by simp)
    have e2 := h (X ^ 2) (by simp)
    rw [integral_eq_rule (by simp)] at e0 e1 e2
    simp only [eval_one, eval_X, eval_pow] at e0 e1 e2
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · unfold first
    compute_degree
  · simp [first]
  · simp [first]
  · simp [first]
  · rintro p ⟨hp, h0, h1, h2⟩
    have h : p.natDegree < 3 := by omega
    refine Polynomial.funext fun x => ?_
    rw [eval_eq_sum_range' h] at h0 h1 h2 ⊢
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h0 h1 h2 ⊢
    have c0 : p.coeff 0 = 1 := by linarith
    have c1 : p.coeff 1 = -5 := by linarith
    have c2 : p.coeff 2 = 4 := by linarith
    simp only [c0, c1, c2, first, eval_mul, eval_sub, eval_one, eval_C, eval_X]
    ring
  · rw [integral_eq_rule hp, h0, h1, h2]
    ring

end Arche.Developments.ThreeHeights.Claim2

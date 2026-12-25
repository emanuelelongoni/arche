import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.ComputeDegree

set_option autoImplicit false

namespace Arche.Developments.ThreeHeights.Claim6

/-!
Certificate for the claim `m6` of `dev.lin.dual.basis.three-heights`: two places and two weights
give the integral up to degree 3, and never up to degree 4.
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

/-- The distance `1 / (2 √3)` of the two places from the middle. -/
noncomputable def h : ℝ := 1 / (2 * √3)

theorem h_sq : h ^ 2 = 1 / 12 := by
  rw [h, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem h_pos : 0 < h := by
  unfold h
  positivity

/-- The rule with the two places `1/2 - h` and `1/2 + h`. -/
theorem integral_eq_two {p : ℝ[X]} (hp : p.natDegree ≤ 3) :
    ∫ x in (0 : ℝ)..1, p.eval x = (p.eval (1 / 2 - h) + p.eval (1 / 2 + h)) / 2 := by
  have hd : p.natDegree < 4 := by omega
  rw [integral_eq_sum hd]
  simp only [eval_eq_sum_range' hd, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  linear_combination -(p.coeff 2 + 3 / 2 * p.coeff 3) * h_sq

/-- The polynomial `(x - a)^2 (x - b)^2` has a positive integral. -/
theorem integral_pos (a b : ℝ) : 0 < ∫ x in (0 : ℝ)..1, ((X - C a) ^ 2 * (X - C b) ^ 2).eval x := by
  refine intervalIntegral.integral_pos one_pos (Polynomial.continuous _).continuousOn
    (fun x _ => ?_) ?_
  · simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    positivity
  · obtain ⟨c, hc, ha, hb⟩ : ∃ c ∈ Set.Icc (0 : ℝ) 1, c ≠ a ∧ c ≠ b := by
      by_cases h0 : (0 : ℝ) ≠ a ∧ (0 : ℝ) ≠ b
      · exact ⟨0, by simp, h0⟩
      by_cases h1 : (1 : ℝ) ≠ a ∧ (1 : ℝ) ≠ b
      · exact ⟨1, by simp, h1⟩
      refine ⟨1 / 2, by constructor <;> norm_num, ?_⟩
      rw [not_and_or, not_not, not_not] at h0 h1
      constructor <;> intro h2 <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> linarith
    refine ⟨c, hc, ?_⟩
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    have := sub_ne_zero.2 ha
    have := sub_ne_zero.2 hb
    positivity

/-- The claim `m6`. -/
theorem certificate :
    -- two different places between 0 and 1
    (0 < 1 / 2 - 1 / (2 * √3) ∧ (1 : ℝ) / 2 - 1 / (2 * √3) < 1 / 2 + 1 / (2 * √3) ∧
      1 / 2 + 1 / (2 * √3) < 1) ∧
    -- with equal weights they give the integral up to degree 3
    (∀ p : ℝ[X], p.natDegree ≤ 3 → ∫ x in (0 : ℝ)..1, p.eval x =
      (p.eval (1 / 2 - 1 / (2 * √3)) + p.eval (1 / 2 + 1 / (2 * √3))) / 2) ∧
    -- no two places and two weights give the integral up to degree 4
    (¬ ∃ a b u w : ℝ, ∀ p : ℝ[X], p.natDegree ≤ 4 →
      u * p.eval a + w * p.eval b = ∫ x in (0 : ℝ)..1, p.eval x) := by
  have hpos := h_pos
  have hlt : h < 1 / 2 := by nlinarith [h_sq, h_pos]
  refine ⟨?_, fun p => integral_eq_two, ?_⟩
  · rw [← h]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨a, b, u, w, H⟩
    have h1 := H ((X - C a) ^ 2 * (X - C b) ^ 2) (by compute_degree)
    have h2 := integral_pos a b
    rw [← h1] at h2
    simp at h2

end Arche.Developments.ThreeHeights.Claim6

import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared

/-! Differentiate Rodrigues' polynomial identity to obtain the Legendre equation. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Rodrigues

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared
open Polynomial Arche.Lessons.Approximation.Legendre

def D (q : ℝ[X]) := (1-X^2) * derivative (derivative q) - 2*X*derivative q

lemma first (n : ℕ) :
    base * derivative (base ^ n) = 2 * (n:ℝ[X]) * X * base ^ n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [derivative_pow, Nat.add_sub_cancel, pow_succ]
    have h : derivative base = 2*X := by norm_num [base]; exact map_ofNat C 2
    rw [h, map_natCast]
    ring

lemma step (n k : ℕ) (q : ℝ[X])
    (h : base * derivative (derivative q) + 2 * ((k:ℝ[X])+1-(n:ℝ[X]))*X*derivative q +
      ((k:ℝ[X])+1)*((k:ℝ[X])-2*(n:ℝ[X]))*q = 0) :
    base * derivative (derivative (derivative q)) +
      2 * (((k+1:ℕ):ℝ[X])+1-(n:ℝ[X]))*X*derivative (derivative q) +
      (((k+1:ℕ):ℝ[X])+1)*(((k+1:ℕ):ℝ[X])-2*(n:ℝ[X]))*derivative q = 0 := by
  have he := congrArg derivative h
  have hb : derivative base = 2*X := by norm_num [base]; exact map_ofNat C 2
  simp only [map_add, derivative_mul, hb, derivative_X, map_zero, map_sub,
    derivative_natCast, derivative_one, derivative_ofNat] at he
  push_cast
  linear_combination he

lemma iter (n k : ℕ) :
    let q := derivative^[k] (base ^ n)
    base * derivative (derivative q) + 2 * ((k:ℝ[X])+1-(n:ℝ[X]))*X*derivative q +
      ((k:ℝ[X])+1)*((k:ℝ[X])-2*(n:ℝ[X]))*q = 0 := by
  induction k with
  | zero =>
    have he := congrArg derivative (first n)
    have hb : derivative base = 2*X := by norm_num [base]; exact map_ofNat C 2
    simp only [derivative_mul, hb, derivative_X, derivative_natCast, derivative_ofNat] at he
    simp only [Function.iterate_zero_apply, Nat.cast_zero]
    linear_combination he
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact step n k _ ih

theorem equation (n : ℕ) : D (P n) = -((n:ℝ[X]) * ((n:ℝ[X])+1)) * P n := by
  have h := iter n n
  unfold base at h
  simp only [P, D, derivative_C_mul, base]
  linear_combination -C ((2^n * (n.factorial:ℝ))⁻¹) * h

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Rodrigues

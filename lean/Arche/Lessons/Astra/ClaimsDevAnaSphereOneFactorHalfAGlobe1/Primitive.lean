import Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared

/-! Differentiate the three-term recurrence and integrate the resulting derivative difference. -/

noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Primitive

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace Topology ENNReal

set_option maxHeartbeats 600000

open Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Shared
open Polynomial Arche.Lessons.Approximation.Legendre


theorem adjacent (n : ℕ) :
    derivative (P (n+1)) = X * derivative (P n) + ((n:ℝ[X])+1) * P n ∧
    X * derivative (P (n+1)) = derivative (P n) + ((n:ℝ[X])+1) * P (n+1) := by
  induction n with
  | zero =>
    have h0 : P 0 = 1 := by simp [P]
    have h1 : P 1 = X := by
      norm_num [P, base]
      simp only [← mul_assoc, ← map_mul]
      norm_num
    simp [h0, h1]
  | succ k ih =>
    have r := recurrence (k+1) (by omega)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one, map_mul,
      map_ofNat, map_natCast] at r
    have d := congrArg derivative r
    simp only [derivative_mul, map_add, map_sub, derivative_X, derivative_one, derivative_ofNat,
      derivative_natCast] at d
    obtain ⟨a,b⟩ := ih
    have hn : (k : ℝ[X])+1+1 ≠ 0 := by
      exact_mod_cast (show k+1+1 ≠ 0 by omega)
    push_cast
    have first : derivative (P (k+1+1)) = X * derivative (P (k+1)) +
        ((k:ℝ[X])+1+1) * P (k+1) := by
      apply mul_left_cancel₀ hn
      linear_combination d + ((k:ℝ[X])+1) * b
    refine ⟨first, ?_⟩
    linear_combination X * first - r + X * b - a

def diff (l : ℕ) := P (l-1) - P (l+1)

theorem derivative_diff {l : ℕ} (hl : 1 ≤ l) :
    derivative (diff l) = - C (2*l+1:ℝ) * P l := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
  rw [diff, Nat.succ_sub_one, map_sub, (adjacent (n+1)).1, (adjacent n).2]
  simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, map_add, map_mul, map_natCast, map_ofNat, map_one]
  ring

lemma diff_at_one (l : ℕ) : (diff l).eval 1 = 0 := by simp [diff, endpoint]

theorem formula {l : ℕ} (hl : 1 ≤ l) (c : ℝ) :
    G l c = (diff l).eval c / (2*l+1:ℝ) := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c) (b := 1)
    (fun x _ => (diff l).hasDerivAt x)
    ((diff l).derivative.continuous.intervalIntegrable _ _)
  rw [diff_at_one, derivative_diff hl] at he
  simp only [eval_mul, eval_neg, eval_C, intervalIntegral.integral_const_mul] at he
  rw [G, eq_div_iff (by positivity)]
  linear_combination -he

theorem alternate {l : ℕ} (hl : 1 ≤ l) (c : ℝ) :
    factor l c = ((P (l-1)).eval c - (P (l+1)).eval c) / ((2*l+1:ℝ)*(1-c)) := by
  unfold Shared.factor
  rw [formula hl, diff, eval_sub, div_div]

end Arche.Lessons.Astra.ClaimsDevAnaSphereOneFactorHalfAGlobe1.Primitive

import Mathlib
namespace Arche.Lessons.Astra.ClaimsStatistics1.Curtain
def s (b : Bool) : ℚ := if b then 1 else -1
def T (x y : ℚ) := if x ≠ y then (x+y)/2 else x-1
def count (P : ℚ → ℚ → Prop) [DecidableRel P] (θ : ℚ) : ℚ :=
  ∑ w : Bool × Bool, if P (θ + s w.1) (θ + s w.2) then 1 else 0

theorem certificate (θ : ℤ) :
    count (fun x y => T x y = θ) θ / 4 = 3/4 ∧
    count (fun x y => T x y = θ ∧ x ≠ y) θ / count (· ≠ ·) θ = 1 ∧
    count (fun x y => T x y = θ ∧ x = y) θ / count (· = ·) θ = 1/2 := by
  have a : (θ:ℚ) + 1 ≠ θ + -1 := by linarith
  have b : (θ:ℚ) + -1 - 1 ≠ θ := by linarith
  have c : ((θ:ℚ)+1+(θ+ -1))/2 = θ := by ring
  have d : ((θ:ℚ)+ -1+(θ+1))/2 = θ := by ring
  simp only [count, Fintype.sum_prod_type, Fintype.sum_bool, T, s, ite_true, Bool.false_eq_true,
    ite_false, ne_eq, a, a.symm, not_false_eq_true, c, d, add_sub_cancel_right]
  norm_num [b]
end Arche.Lessons.Astra.ClaimsStatistics1.Curtain

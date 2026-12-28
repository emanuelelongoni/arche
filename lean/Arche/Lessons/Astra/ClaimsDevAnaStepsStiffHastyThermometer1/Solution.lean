import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer1.Solution
open Real
noncomputable section

def a : ℝ := 10^6 / (10^6 + 1)
def b : ℝ := 1000 / (10^6 + 1)
def y (t : ℝ) := a * cos t + b * sin t - a * exp (-1000 * t)

private lemma decay (t : ℝ) (ht : 0.01 ≤ t) : a * exp (-1000 * t) < 0.0001 := by
  have he : 10000 < exp (1000 * t) := by
    calc
      (10000 : ℝ) < (2.7 : ℝ)^10 := by norm_num
      _ ≤ exp 1 ^ 10 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp ((10 : ℕ) * (1 : ℝ)) := (exp_natCast_mul _ _).symm
      _ ≤ _ := exp_le_exp.mpr (by norm_num; linarith)
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
  unfold a
  linarith

theorem certificate :
    (∀ t, HasDerivAt y (-1000 * (y t - cos t)) t) ∧ y 0 = 0 ∧
    ∀ t, 0.01 ≤ t → a * exp (-1000 * t) < 0.0001 ∧ |y t - cos t| < 0.002 := by
  refine ⟨?_, by simp [y], ?_⟩
  · intro t
    have d := (((hasDerivAt_cos t).const_mul a).add ((hasDerivAt_sin t).const_mul b)).sub
      ((((hasDerivAt_id' t).const_mul (-1000 : ℝ)).exp).const_mul a)
    convert d using 1
    · rfl
    unfold y a b
    ring
  · intro t ht
    have h := decay t ht
    refine ⟨h, ?_⟩
    have hp : 0 < a * exp (-1000 * t) := by unfold a; positivity
    unfold y
    unfold a at h hp ⊢
    unfold b
    rw [abs_lt]
    constructor <;> linarith [sin_le_one t, neg_one_le_sin t, cos_le_one t, neg_one_le_cos t]

end
end Arche.Lessons.Astra.ClaimsDevAnaStepsStiffHastyThermometer1.Solution

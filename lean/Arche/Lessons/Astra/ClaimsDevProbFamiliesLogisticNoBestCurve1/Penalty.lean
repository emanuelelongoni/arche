import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve1.Penalty

open Real Set Metric
open scoped InnerProductSpace

noncomputable section

lemma mid_log (a b : ℝ) :
    2 * log (1 + exp ((a+b)/2)) ≤ log (1 + exp a) + log (1 + exp b) := by
  rw [two_mul, ← exp_le_exp, exp_add, exp_add, exp_log (by positivity),
    exp_log (by positivity), exp_log (by positivity), add_div, exp_add]
  have ha : exp a = exp (a/2) * exp (a/2) := by rw [← exp_add]; ring_nf
  have hb : exp b = exp (b/2) * exp (b/2) := by rw [← exp_add]; ring_nf
  rw [ha, hb]
  nlinarith [sq_nonneg (exp (a/2) - exp (b/2))]

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def loss (z : ι → E) (b : E) := ∑ i, log (1 + exp (-⟪z i, b⟫_ℝ))

def score (z : ι → E) (k : ℝ) (b : E) := -loss z b - k * ‖b‖^2

lemma nonneg (z : ι → E) (b : E) : 0 ≤ loss z b := by
  apply Finset.sum_nonneg
  exact fun i _ => log_nonneg (by linarith [exp_pos (-⟪z i, b⟫_ℝ)])

lemma strict_mid (z : ι → E) {k : ℝ} (hk : 0 < k) (x y : E) (hne : x ≠ y) :
    score z k x + score z k y < 2 * score z k ((1/2 : ℝ) • (x+y)) := by
  have hL : 2 * loss z ((1/2 : ℝ) • (x+y)) ≤ loss z x + loss z y := by
    unfold loss
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [real_inner_smul_right, inner_add_right,
      show -(1/2 * (⟪z i, x⟫_ℝ + ⟪z i, y⟫_ℝ)) = (-⟪z i, x⟫_ℝ + -⟪z i, y⟫_ℝ)/2 by ring]
    exact mid_log _ _
  have hN : 2 * ‖(1/2 : ℝ) • (x+y)‖^2 < ‖x‖^2 + ‖y‖^2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    nlinarith [parallelogram_law_with_norm ℝ x y,
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))]
  unfold score
  linarith [mul_lt_mul_of_pos_left hN hk]

theorem m4 [FiniteDimensional ℝ E] (z : ι → E) {k : ℝ} (hk : 0 < k) :
    ∃! b : E, ∀ x : E, score z k x ≤ score z k b := by
  have hc : Continuous (score z k) := by
    unfold score loss
    fun_prop (disch := intros; positivity)
  let r := Real.sqrt (loss z 0 / k)
  have hr : 0 ∈ closedBall (0 : E) r := mem_closedBall_self (sqrt_nonneg _)
  obtain ⟨b, hb, best⟩ := (isCompact_closedBall (0 : E) r).exists_isMaxOn
    ⟨0, hr⟩ hc.continuousOn
  have maxb (x : E) : score z k x ≤ score z k b := by
    by_cases hx : x ∈ closedBall (0 : E) r
    · exact best hx
    apply le_trans _ (best hr)
    rw [mem_closedBall, dist_zero_right, not_le] at hx
    have e : r^2 = loss z 0 / k := Real.sq_sqrt (div_nonneg (nonneg z 0) hk.le)
    have hw : loss z 0 / k < ‖x‖^2 := by
      rw [← e]
      exact pow_lt_pow_left₀ hx (sqrt_nonneg _) (by decide)
    unfold score
    rw [norm_zero]
    nlinarith [(div_lt_iff₀ hk).mp hw, nonneg z x]
  refine ⟨b, maxb, ?_⟩
  intro c maxc
  by_contra ne
  linarith [strict_mid z hk c b ne, maxc b, maxb ((1/2 : ℝ) • (c+b))]

end
end Arche.Lessons.Astra.ClaimsDevProbFamiliesLogisticNoBestCurve1.Penalty

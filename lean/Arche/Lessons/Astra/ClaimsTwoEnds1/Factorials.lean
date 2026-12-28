import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsTwoEnds1.Factorials
noncomputable section

open Set Filter Topology MeasureTheory Real
local notation "μ" => volume.restrict (Ioi (0:ℝ))

def F (x t : ℝ) := x * exp (-t) / (1 + x*t)
def y (x : ℝ) := ∫ t, F x t ∂μ
def D (x t : ℝ) := exp (-t) / (1 + x*t)^2
def A (x : ℝ) (n : ℕ) (t : ℝ) := exp (-t) * t^n / (1+x*t)
def B (x : ℝ) (n : ℕ) := ∫ t, A x n t ∂μ

lemma mom (n : ℕ) :
    Integrable (fun t => exp (-t) * t^n) μ ∧
    (∫ t, exp (-t) * t^n ∂μ) = n.factorial := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  constructor
  · simpa [IntegrableOn] using GammaIntegral_convergent hn
  · simpa using (Gamma_eq_integral hn).symm.trans (Gamma_nat_eq_factorial n)

variable {x : ℝ}

lemma intA (hx : 0 < x) (n : ℕ) : Integrable (A x n) μ := by
  refine (mom n).1.mono' (show Measurable (A x n) by unfold A; fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [A, Real.norm_of_nonneg (by positivity)]
  exact div_le_self (by positivity) (by nlinarith)

lemma bounds (hx : 0 < x) (n : ℕ) : 0 ≤ B x n ∧ B x n ≤ n.factorial := by
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    unfold A
    positivity
  · rw [← (mom n).2]
    apply integral_mono_ae (intA hx n) (mom n).1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    exact div_le_self (by positivity) (by nlinarith)

lemma step (hx : 0 < x) (n : ℕ) : B x n + x * B x (n+1) = n.factorial := by
  unfold B
  rw [← integral_const_mul, ← integral_add (intA hx n) ((intA hx (n+1)).const_mul x), ← (mom n).2]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  unfold A
  field_simp
  ring

lemma rest (hx : 0 < x) (n : ℕ) :
    y x - ∑ k ∈ Finset.range n, (-1:ℝ)^k * k.factorial * x^(k+1) =
      (-1:ℝ)^n * x^(n+1) * B x n := by
  induction n with
  | zero =>
    simp [y, F, B, A, ← integral_const_mul, mul_div_assoc]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, ← step hx n]
    ring

lemma intF (hx : 0 < x) : Integrable (F x) μ := by
  unfold F
  simpa [F,A,mul_div_assoc] using (intA hx 0).const_mul x

lemma slope (hx : 0 < x) : Integrable (D x) μ ∧ HasDerivAt y (∫ t, D x t ∂μ) x := by
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F)
    (F' := D) (Ioi_mem_nhds hx) ?_ (intF hx) ?_ ?_ (integrableOn_exp_neg_Ioi 0) ?_
  · exact Eventually.of_forall fun z => (show Measurable (F z) by unfold F; fun_prop).aestronglyMeasurable
  · exact (show Measurable (D x) by unfold D; fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    change 0 < z at hz
    change 0 < t at ht
    rw [D, Real.norm_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (one_le_pow₀ (by nlinarith))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    change 0 < z at hz
    change 0 < t at ht
    unfold F D
    convert! ((hasDerivAt_id' z).mul_const (exp (-t))).div
      (((hasDerivAt_id' z).mul_const t).const_add 1) (by dsimp; positivity) using 1
    ring

lemma eqn (hx : 0 < x) : x^2 * deriv y x + y x = x := by
  have E : Tendsto (fun t => -F x t) atTop (𝓝 0) := by
    have e : Tendsto (fun t => exp (-t)) atTop (𝓝 0) := tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have d : Tendsto (fun t => 1+x*t) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hx)
    simpa [F] using ((e.const_mul x).div_atTop d).neg
  have h (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
      HasDerivAt (fun t => -F x t) (x^2 * D x t + F x t) t := by
    change 0 ≤ t at ht
    unfold F D
    convert! ((((hasDerivAt_id' t).neg.exp).const_mul x).div
      (((hasDerivAt_id' t).const_mul x).const_add 1) (by dsimp; positivity)).neg using 1
    simp only [Pi.neg_apply]
    field_simp
    ring
  rw [(slope hx).2.deriv, y, ← integral_const_mul, ← integral_add
    ((slope hx).1.const_mul _) (intF hx)]
  have g := integral_Ioi_of_hasDerivAt_of_nonneg' h (by
    intro t ht
    change 0 < t at ht
    unfold F D
    positivity) E
  simpa [F] using g

theorem certificate (hx : 0 < x) :
    x^2 * deriv y x + y x = x ∧ ∀ n : ℕ,
    |y x - ∑ k ∈ Finset.range n, (-1:ℝ)^k * k.factorial * x^(k+1)| ≤
      n.factorial * x^(n+1) := by
  refine ⟨eqn hx, fun n => ?_⟩
  rw [rest hx, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (by positivity), abs_of_nonneg (bounds hx n).1, mul_comm]
  exact mul_le_mul_of_nonneg_right (bounds hx n).2 (by positivity)

end
end Arche.Lessons.Astra.ClaimsTwoEnds1.Factorials

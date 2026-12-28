import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday1.Logistic

open Real Set Filter Topology
noncomputable section

def clock (s : ℝ) := log (s / (1 - s))

def Solves (x : ℝ → ℝ) (t : ℝ) : Prop := HasDerivAt x (x t * (1 - x t)) t

lemma clock_deriv {s : ℝ} (h : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt clock (1 / (s * (1 - s))) s := by
  have h₀ := h.1
  have h₁ := sub_pos.mpr h.2
  have d := (hasDerivAt_id' s).div ((hasDerivAt_id' s).const_sub 1) h₁.ne'
  convert d.log (div_pos h₀ h₁).ne' using 1
  · rfl
  · simp only [Pi.div_apply]
    field_simp
    ring

lemma elapsed {x : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Icc a b, x t ∈ Ioo (0 : ℝ) 1 ∧ Solves x t) :
    b - a = clock (x b) - clock (x a) := by
  have d (t) (ht : t ∈ Icc a b) : HasDerivAt (clock ∘ x) 1 t := by
    obtain ⟨hx, hd⟩ := h t ht
    have e := (clock_deriv hx).comp t (show HasDerivAt x _ t from hd)
    rwa [one_div, inv_mul_cancel₀ (mul_pos hx.1 (sub_pos.mpr hx.2)).ne'] at e
  obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope (clock ∘ x) (fun _ => 1) hab
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => d t (mem_Icc_of_Ioo ht))
  simpa using (eq_div_iff (sub_pos.mpr hab).ne').mp e

lemma invert {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) : sigmoid (clock p) = p := by
  have h₀ := hp.1
  have h₁ := sub_pos.mpr hp.2
  rw [clock,sigmoid,exp_neg,exp_log (div_pos h₀ h₁)]
  field_simp
  ring

def path (p t : ℝ) := sigmoid (t + clock p)

lemma motion {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    path p 0 = p ∧ (∀ t, path p t ∈ Ioo (0 : ℝ) 1 ∧ Solves (path p) t) ∧
    Tendsto (path p) atTop (𝓝 1) ∧
    ∀ q ∈ Ioo p 1, 0 < clock q - clock p ∧
      ∀ t, path p t = q ↔ t = clock q - clock p := by
  refine ⟨by simp [path,invert hp], fun t => ⟨⟨sigmoid_pos _, sigmoid_lt_one _⟩, ?_⟩,
    tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id), ?_⟩
  · simpa only [Solves,path,Function.comp_def,mul_one] using!
      (hasDerivAt_sigmoid _).comp t ((hasDerivAt_id' t).add_const (clock p))
  intro q hq
  have h : q ∈ Ioo (0:ℝ) 1 := ⟨hp.1.trans hq.1,hq.2⟩
  constructor
  · rw [sub_pos, ← sigmoid_lt_iff, invert hp, invert h]
    exact hq.1
  intro t
  unfold path
  conv_lhs => rhs; rw [← invert h]
  rw [sigmoid_inj, eq_sub_iff_add_eq]

lemma area {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    (∫ s in p..q, 1 / (s * (1 - s))) = clock q - clock p := by
  have mid (s : ℝ) (hs : s ∈ uIcc p q) : s ∈ Ioo (0:ℝ) 1 := by
    rw [uIcc_of_le hpq.le] at hs
    exact ⟨hp.trans_le hs.1, hs.2.trans_lt hq⟩
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => clock_deriv (mid s hs))
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_const.div (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)) fun s hs =>
    (mul_pos (mid s hs).1 (sub_pos.mpr (mid s hs).2)).ne'

lemma decimal : (4.59 : ℝ) < log 99 ∧ log 99 < 4.60 := by
  have h := abs_log_sub_add_sum_range_le (x := 1/100) (by norm_num) 1
  rw [abs_le] at h
  norm_num only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one,
    abs_of_pos (by norm_num : (0 : ℝ) < 1/100)] at h
  have e : log 99 = 2 * log 10 + log (1 - 1/100) := by
    rw [show (99:ℝ) = 10^2 * (1 - 1/100) by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  rw [e,log_ten_eq]
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,log_five_gt_d9,log_five_lt_d9]

theorem m7 :
    (∀ p q : ℝ, 0 < p → p < q → q < 1 →
      (∫ s in p..q, 1 / (s * (1 - s))) = clock q - clock p) ∧
    (∀ (x : ℝ → ℝ) (a b : ℝ), a < b →
      (∀ t ∈ Icc a b, x t ∈ Ioo (0 : ℝ) 1 ∧ Solves x t) →
      b - a = clock (x b) - clock (x a)) ∧
    (∀ p ∈ Ioo (0 : ℝ) 1, ∃ x : ℝ → ℝ, x 0 = p ∧
      (∀ t, x t ∈ Ioo (0 : ℝ) 1 ∧ Solves x t) ∧ Tendsto x atTop (𝓝 1) ∧
      ∀ q ∈ Ioo p 1, 0 < clock q - clock p ∧ ∀ t, x t = q ↔ t = clock q - clock p) ∧
    clock (1/2) - clock (1/100) = log 99 ∧
    clock (99/100) - clock (1/2) = log 99 ∧
    ((4.59 : ℝ) < log 99 ∧ log 99 < 4.60) ∧
    ∀ (x : ℝ → ℝ) (t : ℝ), Solves x (-t) → Solves (fun u => 1 - x (-u)) t := by
  refine ⟨fun _ _ => area, fun _ _ _ => elapsed, fun p hp => ⟨path p,motion hp⟩, ?_, ?_, decimal, ?_⟩
  · unfold clock
    rw [show (1/100 : ℝ) / (1 - 1/100) = (99 : ℝ)⁻¹ by norm_num, log_inv]
    norm_num
  · unfold clock
    norm_num
  intro x t h
  unfold Solves at *
  convert (h.comp t (hasDerivAt_neg' t)).const_sub 1 using 1
  · rfl
  · ring

end
end Arche.Lessons.Astra.ClaimsDevAnaRatesTravelTimeTheLastFriday1.Logistic

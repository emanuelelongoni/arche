import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic

set_option autoImplicit false
open Set Filter Topology Asymptotics
namespace Arche.Lessons.Astra.TreatisesNew.Limits
variable {a m c : ℝ} {f : ℝ → ℝ}

theorem stirling :
    (fun n : ℕ => (n.factorial : ℝ)) ~[atTop]
      fun n => Real.sqrt (2 * n * Real.pi) * (n / Real.exp 1) ^ n :=
  Stirling.factorial_isEquivalent_stirling

theorem uniformDecay (k : ℕ) (C : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ M : ℝ in atTop, ∀ x : ℝ, |x| ≤ C →
      |if x = 0 then 0 else M ^ k * Real.exp (-(M ^ 2) / x ^ 2)| < ε := by
  intro ε he
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (C ^ 2),
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).eventually (gt_mem_nhds he)]
    with M hM hC hε
  intro x hx
  split_ifs with h
  · simpa using he
  rw [abs_of_pos (by positivity)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (pow_nonneg hM.le k)) hε
  rw [div_le_iff₀ (sq_pos_of_ne_zero h)]
  have hx2 : x ^ 2 ≤ M := le_trans (by nlinarith [sq_abs x, abs_nonneg x] : x ^ 2 ≤ C ^ 2) hC
  nlinarith


theorem secondLens (hd : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ f t)
    (hc : HasDerivAt (deriv f) c a) :
    Tendsto (fun h => (f (a + h) - f a - deriv f a * h) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (c / 2)) := by
  refine HasDerivAt.lhopital_zero_nhdsNE
    (f' := fun h => deriv f (a + h) - deriv f a) (g' := fun h => 2 * h) ?_ ?_ ?_ ?_ ?_ ?_
  · have ha : Tendsto (fun h : ℝ => a + h) (𝓝[≠] 0) (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).add
        (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0} : Set ℝ)ᶜ) (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)))
    filter_upwards [ha.eventually hd] with h hh
    have d := ((hh.hasDerivAt.comp_const_add a h).sub_const (f a)).sub
      ((hasDerivAt_id' h).const_mul (deriv f a))
    rw [mul_one] at d
    exact d
  · exact Eventually.of_forall fun h => by simpa using! (hasDerivAt_id' h).pow 2
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact mul_ne_zero two_ne_zero hh
  · have df := hd.self_of_nhds.continuousAt
    have ht : ContinuousAt (fun h => f (a + h) - f a - deriv f a * h) 0 :=
      (((show ContinuousAt f (a + 0) by simpa).comp (continuousAt_const.add continuousAt_id)).sub
        continuousAt_const).sub (continuousAt_const.mul continuousAt_id)
    simpa using ht.continuousWithinAt (s := ({0} : Set ℝ)ᶜ) |>.tendsto
  · simpa using! (continuousAt_id.pow 2 : ContinuousAt (fun x : ℝ => x ^ 2) 0).continuousWithinAt
      (s := ({0} : Set ℝ)ᶜ) |>.tendsto
  · apply (hc.tendsto_slope_zero.div_const 2).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
    ring


theorem bell (hd : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ f t)
    (hc : HasDerivAt (deriv f) (-c) a) (hm : IsLocalMax f a) (ha : f a = 1) (x : ℝ) :
    Tendsto (fun n : ℕ => f (a + x / Real.sqrt n) ^ n) atTop
      (𝓝 (Real.exp (-c / 2 * x ^ 2))) := by
  by_cases hx : x = 0
  · simp [hx, ha]
  have ht : Tendsto (fun n : ℕ => x / Real.sqrt n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop), ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_ne_zero hx (by positivity)
  have h : Tendsto (fun n : ℕ => (n : ℝ) * (f (a + x / Real.sqrt n) - 1)) atTop
      (𝓝 (-c / 2 * x ^ 2)) := by
    apply (((secondLens hd hc).comp ht).mul_const (x ^ 2)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply, hm.deriv_eq_zero, zero_mul, sub_zero, ha, div_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    field_simp
  simpa using Real.tendsto_one_add_pow_exp_of_tendsto h

theorem shrinkingChords {ι : Type*} {l : Filter ι} {u v : ι → ℝ}
    (h : HasDerivAt f m a) (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 a))
    (hi : ∀ᶠ i in l, u i ≤ a ∧ a ≤ v i ∧ u i < v i) :
    Tendsto (fun i => (f (v i) - f (u i)) / (v i - u i)) l (𝓝 m) := by
  have hd : Tendsto (dslope f a) (𝓝 a) (𝓝 m) := by
    simpa [dslope_same, h.deriv] using
      (continuousAt_dslope_same.mpr h.differentiableAt).tendsto
  have mul (t : ℝ) : dslope f a t * (t - a) = f t - f a := by
    by_cases ht : t = a
    · simp [ht]
    rw [dslope_of_ne _ ht, slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr ht)]
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp (hd.comp hu) _ (half_pos he),
    Metric.tendsto_nhds.mp (hd.comp hv) _ (half_pos he), hi] with i h₁ h₂ hi
  simp only [Real.dist_eq, Function.comp_apply, abs_lt] at h₁ h₂ ⊢
  have pos := sub_pos.mpr hi.2.2
  have bound := mul_pos (half_pos he) pos
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ pos]
    nlinarith [mul (u i), mul (v i), mul_le_mul_of_nonneg_right h₁.1.le
      (sub_nonneg.mpr hi.1), mul_le_mul_of_nonneg_right h₂.1.le (sub_nonneg.mpr hi.2.1)]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ pos]
    nlinarith [mul (u i), mul (v i), mul_le_mul_of_nonneg_right h₁.2.le
      (sub_nonneg.mpr hi.1), mul_le_mul_of_nonneg_right h₂.2.le (sub_nonneg.mpr hi.2.1)]


theorem secondRemainder (hd : ∀ᶠ t in 𝓝 a, DifferentiableAt ℝ f t)
    (hc : HasDerivAt (deriv f) c a) :
    Tendsto (fun h => (f (a + h) - f a - deriv f a * h - c / 2 * h ^ 2) / h ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  have ht := (secondLens hd hc).sub_const (c / 2)
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [sub_div _ (c / 2 * h ^ 2), mul_div_cancel_right₀ _ (pow_ne_zero 2 (show h ≠ 0 from hh))]



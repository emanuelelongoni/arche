import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Differentiating under the integral

`J` is an interval with more than one point, open or not, bounded or not. The derivative with
respect to the parameter is taken within `J`, so it is one-sided at an end point of `J`.
Mathlib's theorems on the derivative of a parametric integral are not used.
-/

set_option autoImplicit false

open Set Filter Topology MeasureTheory

namespace Arche.Lessons.First.W5Exchange.Parameter

/-- The choice before Step 1. There is a closed bounded interval `K ⊆ J` with more than one point
that contains all points of `J` close to `t`. -/
theorem exists_closed_interval {J : Set ℝ} (hJ : J.OrdConnected) (hn : J.Nontrivial) {t : ℝ}
    (ht : t ∈ J) :
    ∃ u v, u < v ∧ t ∈ Icc u v ∧ Icc u v ⊆ J ∧ ∃ r > 0, ∀ s ∈ J, |s - t| < r → s ∈ Icc u v := by
  -- On the left take a smaller point of `J`, or `t` itself if there is none.
  have left : ∃ u ∈ J, u ≤ t ∧ (u = t → ∀ s ∈ J, t ≤ s) ∧
      ∃ r > 0, ∀ s ∈ J, |s - t| < r → u ≤ s := by
    by_cases h : ∃ u ∈ J, u < t
    · obtain ⟨u, hu, hut⟩ := h
      refine ⟨u, hu, hut.le, fun e => absurd e hut.ne, t - u, sub_pos.mpr hut, fun s _ hs => ?_⟩
      linarith [(abs_lt.mp hs).1]
    · push Not at h
      exact ⟨t, ht, le_rfl, fun _ => h, 1, one_pos, fun s hs _ => h s hs⟩
  -- On the right in the same way.
  have right : ∃ v ∈ J, t ≤ v ∧ (v = t → ∀ s ∈ J, s ≤ t) ∧
      ∃ r > 0, ∀ s ∈ J, |s - t| < r → s ≤ v := by
    by_cases h : ∃ v ∈ J, t < v
    · obtain ⟨v, hv, htv⟩ := h
      refine ⟨v, hv, htv.le, fun e => absurd e htv.ne', v - t, sub_pos.mpr htv, fun s _ hs => ?_⟩
      linarith [(abs_lt.mp hs).2]
    · push Not at h
      exact ⟨t, ht, le_rfl, fun _ => h, 1, one_pos, fun s hs _ => h s hs⟩
  obtain ⟨u, hu, hut, eu, r, hr, hur⟩ := left
  obtain ⟨v, hv, htv, ev, r', hr', hvr⟩ := right
  refine ⟨u, v, ?_, ⟨hut, htv⟩, hJ.out hu hv, min r r', lt_min hr hr', fun s hs h =>
    ⟨hur s hs (h.trans_le (min_le_left _ _)), hvr s hs (h.trans_le (min_le_right _ _))⟩⟩
  -- If both choices were `t`, then `J` would have only one point.
  refine lt_of_le_of_ne (hut.trans htv) fun e => ?_
  have e1 : u = t := le_antisymm hut (e ▸ htv)
  have e2 : v = t := e ▸ e1
  obtain ⟨s, hs, hst⟩ := hn.exists_ne t
  exact hst (le_antisymm (ev e2 s hs) (eu e1 s hs))

/-- The mean value theorem on `J`: a difference quotient is a value of the derivative at a point
between `t` and `t + h`. -/
theorem quotient_eq_value {J : Set ℝ} (hJ : J.OrdConnected) {φ φ' : ℝ → ℝ}
    (hd : ∀ s ∈ J, HasDerivWithinAt φ (φ' s) J s) {t h : ℝ} (ht : t ∈ J) (h0 : h ≠ 0)
    (hth : t + h ∈ J) :
    ∃ s ∈ J, |s - t| < |h| ∧ (φ (t + h) - φ t) / h = φ' s := by
  have key (p q : ℝ) (hp : p ∈ J) (hq : q ∈ J) (hpq : p < q) :
      ∃ s ∈ Ioo p q, φ' s = (φ q - φ p) / (q - p) :=
    exists_hasDerivAt_eq_slope φ φ' hpq
      (fun s hs => ((hd s (hJ.out hp hq hs)).continuousWithinAt).mono (hJ.out hp hq))
      fun s hs => (hd s (hJ.out hp hq (Ioo_subset_Icc_self hs))).hasDerivAt
        (mem_of_superset (Icc_mem_nhds hs.1 hs.2) (hJ.out hp hq))
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · obtain ⟨s, hs, e⟩ := key (t + h) t hth ht (by linarith)
    refine ⟨s, hJ.out hth ht (Ioo_subset_Icc_self hs), ?_, ?_⟩
    · rw [abs_of_neg hneg, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    · rw [e, show t - (t + h) = -h by ring, div_neg, ← neg_div, neg_sub]
  · obtain ⟨s, hs, e⟩ := key t (t + h) ht hth (by linarith)
    refine ⟨s, hJ.out ht hth (Ioo_subset_Icc_self hs), ?_, ?_⟩
    · rw [abs_of_pos hpos, abs_lt]; constructor <;> linarith [hs.1, hs.2]
    · rw [e, add_sub_cancel_left]

/-- Step 1. One step `δ` serves for all points `x` of `[a, b]`. -/
theorem quotients_close {J : Set ℝ} (hJ : J.OrdConnected) (hn : J.Nontrivial) {a b : ℝ}
    {f f' : ℝ → ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, ∀ t ∈ J, HasDerivWithinAt (fun s => f s x) (f' t x) J t)
    (hf' : ContinuousOn (fun p : ℝ × ℝ => f' p.1 p.2) (J ×ˢ Icc a b)) {t : ℝ} (ht : t ∈ J)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc a b, ∀ h, h ≠ 0 → |h| < δ → t + h ∈ J →
      |(f (t + h) x - f t x) / h - f' t x| ≤ ε := by
  obtain ⟨u, v, -, htK, hK, r, hr, hrK⟩ := exists_closed_interval hJ hn ht
  -- The derivative is uniformly continuous on `K × [a, b]`.
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => f' p.1 p.2) (Icc u v ×ˢ Icc a b) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hf'.mono (prod_mono hK Subset.rfl))
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  have close (x : ℝ) (hx : x ∈ Icc a b) (s : ℝ) (hs : s ∈ Icc u v) (hst : |s - t| < η) :
      |f' s x - f' t x| ≤ ε := by
    have := hu (s, x) ⟨hs, hx⟩ (t, x) ⟨htK, hx⟩
      (by rw [Prod.dist_eq, dist_self, Real.dist_eq]; exact max_lt hst hη)
    exact (Real.dist_eq _ _ ▸ this).le
  refine ⟨min η r, lt_min hη hr, fun x hx h h0 hh hth => ?_⟩
  -- The intermediate point `s` may depend on `x`, but `|s - t| < δ` holds for all `x`.
  obtain ⟨s, hs, hsh, e⟩ := quotient_eq_value hJ (hd x hx) ht h0 hth
  rw [e]
  exact close x hx s (hrK s hs (hsh.trans (hh.trans_le (min_le_right _ _))))
    (hsh.trans (hh.trans_le (min_le_left _ _)))

/-- **`ana.exchange.parameter.proof`.** If `f` is continuous on `J × [a, b]` and has a derivative
with respect to the first variable that is continuous on `J × [a, b]`, then the integral of `f`
over `[a, b]` is differentiable on `J`, and its derivative is the integral of the derivative. -/
theorem exchange_parameter {J : Set ℝ} (hJ : J.OrdConnected) (hn : J.Nontrivial) {a b : ℝ}
    (hab : a < b) {f f' : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (J ×ˢ Icc a b))
    (hd : ∀ x ∈ Icc a b, ∀ t ∈ J, HasDerivWithinAt (fun s => f s x) (f' t x) J t)
    (hf' : ContinuousOn (fun p : ℝ × ℝ => f' p.1 p.2) (J ×ˢ Icc a b)) :
    ∀ t ∈ J, HasDerivWithinAt (fun s => ∫ x in a..b, f s x) (∫ x in a..b, f' t x) J t := by
  intro t ht
  -- Step 2. All functions of `x` that occur are continuous, so they are integrable.
  have int {k : ℝ → ℝ → ℝ} (hk : ContinuousOn (fun p : ℝ × ℝ => k p.1 p.2) (J ×ˢ Icc a b))
      {s : ℝ} (hs : s ∈ J) : IntervalIntegrable (k s) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab.le]
    exact hk.comp (f := fun x => (s, x)) (by fun_prop) fun x hx => ⟨hs, hx⟩
  -- The difference of the quotient and the integral is the integral of the difference in Step 1.
  have bound {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ h, h ≠ 0 → |h| < δ → t + h ∈ J →
      |((∫ x in a..b, f (t + h) x) - ∫ x in a..b, f t x) / h - ∫ x in a..b, f' t x|
        ≤ ε * (b - a) := by
    obtain ⟨δ, hδ, H⟩ := quotients_close hJ hn hd hf' ht hε
    refine ⟨δ, hδ, fun h h0 hh hth => ?_⟩
    have e : ((∫ x in a..b, f (t + h) x) - ∫ x in a..b, f t x) / h - ∫ x in a..b, f' t x
        = ∫ x in a..b, ((f (t + h) x - f t x) / h - f' t x) := by
      rw [intervalIntegral.integral_sub (((int hf hth).sub (int hf ht)).div_const h) (int hf' ht),
        intervalIntegral.integral_div, intervalIntegral.integral_sub (int hf hth) (int hf ht)]
    rw [e, ← Real.norm_eq_abs, ← abs_of_pos (sub_pos.mpr hab)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [uIoc_of_le hab.le] at hx
    exact H x (Ioc_subset_Icc_self hx) h h0 hh hth
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨δ, hδ, H⟩ := bound (div_pos (half_pos hε) hba)
  refine ⟨δ, hδ, fun {s} hs hst => ?_⟩
  have h := H (s - t) (sub_ne_zero.mpr hs.2) hst (by rw [add_sub_cancel]; exact hs.1)
  rw [add_sub_cancel, div_mul_cancel₀ _ hba.ne'] at h
  rw [slope_def_field, Real.dist_eq]
  linarith

end Arche.Lessons.First.W5Exchange.Parameter

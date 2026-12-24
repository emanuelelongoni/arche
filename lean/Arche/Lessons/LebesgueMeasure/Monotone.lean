import Mathlib

open Set Filter Topology MeasureTheory
namespace Arche.Lessons.LebesgueMeasure.Monotone

open intervalIntegral
noncomputable section

private def diff (F : ℝ → ℝ) (h x : ℝ) := h⁻¹ * (F (x+h) - F x)

private lemma estimate {a b h : ℝ} (hh : 0 < h)
    {F : ℝ → ℝ} (hc : Continuous F) (hm : Monotone F)
    (endpt : ∀ x ≥ b, F x = F b) :
    (∫ x in a..b, diff F h x) ≤ F b - F a := by
  have int (u v) := hc.intervalIntegrable u v (μ := volume)
  have shift : Continuous (fun x => F (x+h)) := hc.comp (continuous_id.add continuous_const)
  unfold diff
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (shift.intervalIntegrable _ _) (int _ _),
    integral_comp_add_right]
  have cancel : (∫ x in a+h..b+h, F x) - (∫ x in a..b, F x) =
      (∫ x in b..b+h, F x) - ∫ x in a..a+h, F x := by
    linarith [integral_add_adjacent_intervals (int a (a+h)) (int (a+h) (b+h)),
      integral_add_adjacent_intervals (int a b) (int b (b+h))]
  rw [cancel]
  have hi := integral_mono_on (show b ≤ b+h by linarith) (int b (b+h))
    (intervalIntegrable_const (c := F b)) (fun x hx => (endpt x hx.1).le)
  have lo := integral_mono_on (show a ≤ a+h by linarith)
    (intervalIntegrable_const (c := F a)) (int a (a+h)) (fun _ hx => hm hx.1)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at hi lo
  rw [inv_mul_le_iff₀ hh]
  linarith

/-- ana.lebesgue.monotone.proof, step 3. Fatou on forward differences.
At points where differentiability fails Lean's derivative is zero. -/
theorem derivativeBound {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hm : MonotoneOn f (Icc a b)) :
    (∫ x in a..b, deriv f x) ≤ f b - f a := by
  let p := fun x => max a (min x b)
  have hp (x) : p x ∈ Icc a b := ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩
  let F := f ∘ p
  have cont : Continuous F := hc.comp_continuous (by unfold p; fun_prop) hp
  have mono : Monotone F := fun _ _ h => hm (hp _) (hp _) (by unfold p; gcongr)
  have agree (x) (hx : x ∈ Icc a b) : F x = f x := by
    simp [F,p,min_eq_left hx.2,max_eq_right hx.1]
  have last (x) (hx : b ≤ x) : F x = F b := by simp [F,p,min_eq_right hx]
  let h (n : ℕ) := 1 / ((n:ℝ)+1)
  have pos (n) : 0 < h n := by unfold h; positivity
  have tends : Tendsto h atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (pos n).ne'⟩
  let μ := volume.restrict (Ioo a b)
  let G (n : ℕ) := diff F (h n)
  have cg (n) : Continuous (G n) := by unfold G diff; fun_prop
  have nn (n x) : 0 ≤ G n x :=
    mul_nonneg (inv_nonneg.mpr (pos n).le)
      (sub_nonneg.mpr (mono (le_add_of_nonneg_right (pos n).le)))
  have est (n) : (∫⁻ x, ENNReal.ofReal (G n x) ∂μ) ≤ ENNReal.ofReal (f b - f a) := by
    have e := estimate (a := a) (pos n) cont mono last
    rw [agree b (right_mem_Icc.mpr hab),agree a (left_mem_Icc.mpr hab),
      integral_of_le hab,← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at e
    have ig : Integrable (G n) μ :=
      ((cg n).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal ig (Eventually.of_forall (nn n))]
    exact ENNReal.ofReal_le_ofReal e
  have point : ∀ᵐ x ∂μ, 0 ≤ deriv f x ∧ ENNReal.ofReal (deriv f x) ≤
      liminf (fun n => ENNReal.ofReal (G n x)) atTop := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := a) (b := b))] with x hx
    by_cases hd : DifferentiableAt ℝ f x
    · have eq : F =ᶠ[𝓝 x] f := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using agree y (Ioo_subset_Icc_self hy)
      have t : Tendsto (fun n => G n x) atTop (𝓝 (deriv f x)) :=
        (hasDerivAt_iff_tendsto_slope_zero.mp (hd.hasDerivAt.congr_of_eventuallyEq eq)).comp tends
      exact ⟨ge_of_tendsto t (Eventually.of_forall fun n => nn n x),
        (ENNReal.tendsto_ofReal t).liminf_eq.ge⟩
    · simp [deriv_zero_of_not_differentiableAt hd]
  have fatou := lintegral_liminf_le' (μ := μ) (u := atTop)
    (f := fun n x => ENNReal.ofReal (G n x)) (fun n => (cg n).measurable.ennreal_ofReal.aemeasurable)
  have bound := (lintegral_mono_ae (point.mono fun _ hx => hx.2)).trans
    (fatou.trans (liminf_le_of_frequently_le (Eventually.of_forall est).frequently))
  rw [integral_of_le hab,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    integral_eq_lintegral_of_nonneg_ae (point.mono fun _ hx => hx.1)
      (measurable_deriv f).aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq
    (ENNReal.toReal_ofReal (sub_nonneg.mpr
      (hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)))

end
end Arche.Lessons.LebesgueMeasure.Monotone

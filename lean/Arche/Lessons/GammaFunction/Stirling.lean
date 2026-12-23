import Mathlib

open Real Set Filter MeasureTheory Topology
namespace Arche.Lessons.GammaFunction.Stirling

noncomputable def phi (v : ℝ) := v - log (1+v)
noncomputable def H (x : ℝ) := (Ioi (-√x)).indicator (fun u => exp (-(x*phi (u/√x))))

lemma scale {x : ℝ} (hx : 0 < x) :
    Gamma (x+1) = √x * (x / exp 1)^x * ∫ u, H x u := by
  let k := fun t : ℝ => exp (-t) * t^x
  have hs := sqrt_pos.2 hx
  have ss := mul_self_sqrt hx.le
  have sub := integral_comp_mul_left_Ioi' k 0 hs
  rw [mul_zero, smul_eq_mul, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self _ (√x)] at sub
  rw [Gamma_eq_integral (add_pos hx one_pos), add_sub_cancel_right]
  change (∫ t in Ioi 0, k t) = _
  rw [← sub, mul_assoc, ← integral_const_mul ((x/exp 1)^x)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only [H]
  by_cases hu : -√x < u
  · rw [indicator_of_mem (show u+√x ∈ Ioi 0 by simp; linarith),
      indicator_of_mem (show u ∈ Ioi (-√x) from hu)]
    have hv : 0 < 1+u/√x := by
      have : -1 < u/√x := (lt_div_iff₀ hs).2 (by linarith)
      linarith
    have e : √x*(u+√x) = x*(1+u/√x) := by
      rw [mul_add, ss, mul_add, mul_one, ← mul_div_assoc,
        show x*u = √x*u*√x by rw [mul_right_comm, ss], mul_div_cancel_right₀ _ hs.ne']
      ring
    dsimp only [k, phi]
    rw [e, rpow_def_of_pos (mul_pos hx hv), rpow_def_of_pos (div_pos hx (exp_pos _)),
      log_mul hx.ne' hv.ne', log_div hx.ne' (exp_pos _).ne', log_exp, ← exp_add, ← exp_add]
    congr 1
    ring
  · rw [indicator_of_notMem (show u+√x ∉ Ioi 0 by simp; linarith),
      indicator_of_notMem (show u ∉ Ioi (-√x) from hu), mul_zero]

lemma derivative {v : ℝ} (hv : -1 < v) : HasDerivAt phi (v/(1+v)) v := by
  have h : 0 < 1+v := by linarith
  convert (hasDerivAt_id' v).sub (((hasDerivAt_id' v).const_add 1).log h.ne') using 1
  · rfl
  · field_simp
    ring

lemma area {v : ℝ} (hv : -1 < v) :
    phi v = ∫ s in (0:ℝ)..v, s/(1+s) := by
  have h : ∀ s ∈ uIcc 0 v, -1 < s := by
    intro s hs
    exact lt_of_lt_of_le (lt_min (by norm_num) hv) hs.1
  have c : ContinuousOn (fun s : ℝ => s/(1+s)) (uIcc 0 v) :=
    continuousOn_id.div (continuousOn_const.add continuousOn_id) fun s hs =>
      show 1+s ≠ 0 by linarith [h s hs]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => derivative (h s hs))
    (c.intervalIntegrable)]
  simp [phi]

lemma negative {v : ℝ} (hv : -1 < v) (hv' : v ≤ 0) : v^2/2 ≤ phi v := by
  rw [area hv, intervalIntegral.integral_symm]
  have c : ContinuousOn (fun s : ℝ => s/(1+s)) (uIcc v 0) := by
    rw [uIcc_of_le hv']
    exact continuousOn_id.div (continuousOn_const.add continuousOn_id) fun s hs =>
      show 1+s ≠ 0 by linarith [hs.1]
  have h := intervalIntegral.integral_mono_on (μ := volume) hv' c.intervalIntegrable
    (continuous_id.intervalIntegrable v 0) (fun s hs => by
      change s/(1+s) ≤ s
      rw [div_le_iff₀ (by linarith [hs.1] : 0 < 1+s)]
      nlinarith [sq_nonneg s])
  simp only [id_eq, integral_id] at h
  linarith

lemma positive {v : ℝ} (hv : 0 ≤ v) : v^2/(2*(1+v)) ≤ phi v := by
  rw [area (by linarith)]
  have c : ContinuousOn (fun s : ℝ => s/(1+s)) (uIcc 0 v) := by
    rw [uIcc_of_le hv]
    exact continuousOn_id.div (continuousOn_const.add continuousOn_id) fun s hs =>
      show 1+s ≠ 0 by linarith [hs.1]
  have h := intervalIntegral.integral_mono_on (μ := volume) hv
    ((continuous_id.div_const (1+v)).intervalIntegrable 0 v) c.intervalIntegrable
    (fun s hs => div_le_div_of_nonneg_left hs.1 (by linarith [hs.1]) (by linarith [hs.2]))
  simp only [id_eq, intervalIntegral.integral_div, integral_id, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero] at h
  rw [← div_div]
  exact h

lemma quadratic : Tendsto (fun v => phi v / v^2) (𝓝[≠] 0) (𝓝 (1/2)) := by
  have ev : ∀ᶠ v : ℝ in 𝓝[≠] 0, -1 < v :=
    (lt_mem_nhds (by norm_num : (-1:ℝ) < 0)).filter_mono nhdsWithin_le_nhds
  have ne : ∀ᶠ v : ℝ in 𝓝[≠] 0, v ≠ 0 := self_mem_nhdsWithin
  apply HasDerivAt.lhopital_zero_nhdsNE (f' := fun v => v/(1+v)) (g' := fun v => 2*v)
  · exact ev.mono fun _ h => derivative h
  · exact Eventually.of_forall fun v => by simpa using (hasDerivAt_pow 2 v)
  · exact ne.mono fun _ h => mul_ne_zero two_ne_zero h
  · simpa [phi] using (derivative (show (-1:ℝ) < 0 by norm_num)).continuousAt.continuousWithinAt
      (s := {0}ᶜ) |>.tendsto
  · simpa [Pi.pow_def] using (continuousAt_id.pow 2 (x := (0:ℝ))).continuousWithinAt (s := {0}ᶜ) |>.tendsto
  · have c : ContinuousAt (fun v : ℝ => 1/(2*(1+v))) 0 := by fun_prop (disch := norm_num)
    have h : Tendsto (fun v : ℝ => 1/(2*(1+v))) (𝓝[≠] 0) (𝓝 (1/2)) := by
      simpa using c.continuousWithinAt (s := {0}ᶜ) |>.tendsto
    apply h.congr'
    filter_upwards [ne, ev] with v hv hv'
    have h1 : 0 < 1+v := by linarith
    field_simp

lemma pointwise (u : ℝ) :
    Tendsto (fun x => H x u) atTop (𝓝 (exp (-(1/2)*u^2))) := by
  have h : Tendsto (fun x => x*phi (u/√x)) atTop (𝓝 ((1/2)*u^2)) := by
    by_cases hu : u = 0
    · simp [hu, phi]
    have t : Tendsto (fun x => u/√x) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_sqrt_atTop, ?_⟩
      filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      exact div_ne_zero hu (sqrt_pos.2 hx).ne'
    apply ((quadratic.comp t).mul_const (u^2)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply, div_pow, sq_sqrt hx.le]
    field_simp
  rw [neg_mul]
  apply h.neg.rexp.congr'
  filter_upwards [tendsto_sqrt_atTop.eventually (eventually_gt_atTop (-u))] with x hx
  simp only [H, indicator_of_mem (show u ∈ Ioi (-√x) by simp; linarith)]

noncomputable def g (u : ℝ) :=
  if u ≤ 0 then exp (-(1/2)*u^2) else exp (-(u^2/(2*(1+u))))

lemma bound {x : ℝ} (hx : 1 ≤ x) (u : ℝ) : ‖H x u‖ ≤ g u := by
  have hx' : 0 < x := by linarith
  have hs := sqrt_pos.2 hx'
  have e : x*(u/√x)^2 = u^2 := by rw [div_pow, sq_sqrt hx'.le, mul_div_cancel₀ _ hx'.ne']
  unfold H g
  by_cases hu : -√x < u
  · rw [indicator_of_mem (show u ∈ Ioi (-√x) from hu), Real.norm_of_nonneg (exp_pos _).le]
    split_ifs with k
    · have h := negative (show -1 < u/√x from (lt_div_iff₀ hs).2 (by linarith))
        (div_nonpos_of_nonpos_of_nonneg k hs.le)
      apply exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left h hx'.le]
    · have h := lt_of_not_ge k
      have m := mul_le_mul_of_nonneg_left (positive (div_nonneg h.le hs.le)) hx'.le
      rw [← mul_div_assoc, e] at m
      apply exp_le_exp.mpr
      apply neg_le_neg
      exact le_trans (div_le_div_of_nonneg_left (sq_nonneg u) (by positivity)
        (by gcongr; exact div_le_self h.le (one_le_sqrt.mpr hx))) m
  · rw [indicator_of_notMem (show u ∉ Ioi (-√x) from hu), norm_zero]
    split <;> positivity

lemma majorant : Integrable g := by
  have hi := integrable_exp_neg_mul_sq (show (0:ℝ) < 1/2 by norm_num)
  have hj := (integrableOn_exp_mul_Ioi (show -(1/2:ℝ) < 0 by norm_num) 0).const_mul (exp (1/2))
  apply (hi.add ((integrable_indicator_iff measurableSet_Ioi).2 hj)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold g; exact Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop))
  filter_upwards with u
  simp only [g, Pi.add_apply]
  by_cases h : u ≤ 0
  · rw [ite_eq_left h, indicator_of_notMem (show u ∉ Ioi 0 from not_lt.mpr h), add_zero,
      Real.norm_of_nonneg (exp_pos _).le]
  · have hu := lt_of_not_ge h
    rw [ite_eq_right h, indicator_of_mem (show u ∈ Ioi 0 from hu), Real.norm_of_nonneg (exp_pos _).le]
    apply le_add_of_nonneg_of_le (exp_pos _).le
    rw [← exp_add, exp_le_exp]
    field_simp
    nlinarith

lemma laplace : Tendsto (fun x => ∫ u, H x u) atTop (𝓝 (√(2*π))) := by
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := H) (f := fun u => exp (-(1/2)*u^2)) (l := atTop) g
    (Eventually.of_forall fun x => by
      apply Measurable.aestronglyMeasurable
      unfold H phi
      exact Measurable.indicator (by fun_prop) measurableSet_Ioi)
    ((eventually_ge_atTop 1).mono fun _ hx => Eventually.of_forall (bound hx))
    majorant (Eventually.of_forall pointwise)
  rw [integral_gaussian, show π / (1/2) = 2*π by ring] at h
  exact h

/-- ana.gamma.stirling.proof by the rescaled Laplace integral for real x. -/
theorem stirling : Tendsto (fun x : ℝ => Gamma (x+1) / (√(2*π*x)*(x/exp 1)^x))
    atTop (𝓝 1) := by
  have h := laplace.div_const (√(2*π))
  rw [div_self (by positivity)] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [scale hx, sqrt_mul (by positivity : 0 ≤ 2*π)]
  field_simp

end Arche.Lessons.GammaFunction.Stirling

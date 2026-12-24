import Mathlib
open Real Filter MeasureTheory Set
open scoped Topology
namespace Arche.Lessons.Asymptotics.Laplace
noncomputable section
variable {a b c : ℝ} {f g : ℝ → ℝ}
def coeff (f : ℝ → ℝ) (c x : ℝ) :=
  if x = c then iteratedDeriv 2 f c / 2 else (f x - f c) / (x-c)^2

lemma taylor (hd : ContDiffAt ℝ 2 f c) (hm : IsLocalMax f c) :
    ContinuousAt (coeff f c) c := by
  let U := {x | ContDiffAt ℝ 2 f x}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ h =>
    ContDiffAt.eventually h (by norm_num)
  have hc : c ∈ U := hd
  have hh : ContDiffOn ℝ 2 f U := fun _ h => ContDiffAt.contDiffWithinAt h
  have h2 : ContinuousAt (fun x => iteratedDeriv 2 f x / 2) c := by
    have H := hh.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) ho.uniqueDiffOn
    apply ContinuousAt.div_const
    apply ContinuousOn.continuousAt _ (ho.mem_nhds hc)
    exact H.congr fun x hx => (iteratedDerivWithin_eq_iteratedDeriv ho.uniqueDiffOn
      (show ContDiffAt ℝ (↑(2:ℕ)) f x by simpa using (show ContDiffAt ℝ 2 f x from hx)) hx).symm
  apply Metric.continuousAt_iff.mpr
  intro ε he
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    ((ho.eventually_mem hc).and (h2.eventually (Metric.ball_mem_nhds _ he)))
  refine ⟨δ,hδ,fun x hx => ?_⟩
  by_cases eq : c = x
  · subst x; simpa
  have sub : ∀ y ∈ uIcc c x, dist y c < δ := by
    intro y hy
    rw [dist_comm]
    exact (Real.dist_left_le_of_mem_uIcc hy).trans_lt (by rwa [dist_comm])
  obtain ⟨y,hy,hy'⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) eq
    (by norm_num; exact hh.mono (show uIcc c x ⊆ U from fun t ht => (h (sub t ht)).1))
  rw [taylorWithinEval_succ, taylor_within_zero_eval,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc eq)
      (hd.of_le (by norm_num)) left_mem_uIcc] at hy'
  norm_num [iteratedDeriv_one, hm.deriv_eq_zero, Nat.factorial] at hy'
  have e : coeff f c x = iteratedDeriv 2 f y / 2 := by
    rw [coeff, ite_eq_right (Ne.symm eq), hy']
    field_simp [sub_ne_zero.mpr (Ne.symm eq)]
  rw [e, coeff, ite_eq_left rfl]
  exact (h (sub y (uIoo_subset_uIcc_self hy))).2

def W (f g : ℝ → ℝ) (c L x : ℝ) := g x * exp (L * (f x - f c))

lemma far {S : Set ℝ} (hs : IsCompact S) (hf : ContinuousOn f S)
    (hg : ContinuousOn g S) (h : ∀ x ∈ S, f x < f c) :
    Tendsto (fun L => √L * ∫ x in S, W f g c L x) atTop (𝓝 0) := by
  rcases S.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨x,hx,hmax⟩ := hs.exists_isMaxOn ne hf
  obtain ⟨y,_,hgmax⟩ := hs.exists_isMaxOn ne hg.norm
  have hp := sub_pos.mpr (h x hx)
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) _ hp).mul_const
    (‖g y‖ * volume.real S)
  rw [zero_mul] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [norm_mul, Real.norm_of_nonneg (sqrt_nonneg _), sqrt_eq_rpow, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← mul_assoc, mul_comm _ ‖g y‖]
  apply norm_setIntegral_le_of_norm_le_const hs.measure_lt_top
  intro t ht'
  rw [W, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul (hgmax ht') (exp_le_exp.mpr (by nlinarith [show f t ≤ f x from hmax ht']))
    (exp_pos _).le (norm_nonneg _)

lemma scaled (L u : ℝ) (hL : 0 < L) :
    L * (f (c + u / √L) - f c) = coeff f c (c + u / √L) * u^2 := by
  by_cases hu : u = 0
  · simp [hu]
  rw [coeff, ite_eq_right (by simp [hu, (sqrt_pos.mpr hL).ne']), add_sub_cancel_left, div_pow, sq_sqrt hL.le]
  field_simp

lemma near {S : Set ℝ} (hs : MeasurableSet S) (hc : S ∈ 𝓝 c)
    (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (ht : ContinuousAt (coeff f c) c) {M : ℝ} (hm : ∀ t ∈ S, ‖g t‖ ≤ M)
    {k : ℝ} (hk : 0 < k) (he : coeff f c c = -(k/2))
    (hb : ∀ t ∈ S, coeff f c t ≤ -(k/4)) :
    Tendsto (fun L => √L * ∫ t in S, W f g c L t) atTop (𝓝 (g c * √(2*π/k))) := by
  classical
  let F := fun (L u : ℝ) => S.indicator (W f g c L) (c + u / √L)
  have changeVar (L : ℝ) : (∫ u, F L u) = √L * ∫ t in S, W f g c L t := by
    have H := Measure.integral_comp_mul_left (fun v => S.indicator (W f g c L) (c+v)) (√L)⁻¹
    simp only [inv_inv, abs_of_nonneg (sqrt_nonneg _), smul_eq_mul, inv_mul_eq_div] at H
    rw [integral_add_left_eq_self, integral_indicator hs] at H
    exact H
  simp_rw [← changeVar]
  have target : g c * √(2*π/k) = ∫ u : ℝ, g c * exp (-(k/2)*u^2) := by
    rw [integral_const_mul, integral_gaussian, show π / (k/2) = 2*π/k by ring]
  rw [target]
  apply tendsto_integral_filter_of_dominated_convergence (fun u => M * exp (-(k/4)*u^2))
  · filter_upwards with L
    have hw : ContinuousOn (W f g c L) S := hg.mul
      ((continuousOn_const.mul (hf.sub continuousOn_const)).rexp)
    have hme : Measurable (S.indicator (W f g c L)) :=
      hw.measurable_piecewise continuousOn_const hs
    exact (hme.comp (by fun_prop : Measurable (fun u : ℝ => c + u / √L))).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with L hL
    apply Eventually.of_forall
    intro u
    by_cases h : c + u / √L ∈ S
    · simp only [F, indicator_of_mem h, W, norm_mul, Real.norm_of_nonneg (exp_pos _).le, scaled L u hL]
      exact mul_le_mul (hm _ h) (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (hb _ h) (sq_nonneg _))) (exp_pos _).le
        ((norm_nonneg _).trans (hm _ h))
    · have hM := (norm_nonneg _).trans (hm c (mem_of_mem_nhds hc))
      simp only [F, indicator_of_notMem h, norm_zero]
      positivity
  · exact (integrable_exp_neg_mul_sq (by positivity : 0 < k/4)).const_mul _
  · apply Eventually.of_forall
    intro u
    have hu : Tendsto (fun L : ℝ => c + u / √L) atTop (𝓝 c) := by
      simpa using (tendsto_const_nhds (x := c)).add
        ((tendsto_const_nhds (x := u)).div_atTop tendsto_sqrt_atTop)
    have H := ((hg.continuousAt hc).tendsto.comp hu).mul
      (((ht.tendsto.comp hu).mul_const (u^2)).rexp)
    rw [he] at H
    apply H.congr'
    filter_upwards [hu.eventually hc, eventually_gt_atTop 0] with L h hL
    simp only [Function.comp_def, F, indicator_of_mem h, W, scaled L u hL]

/-- ana.asymptotics.laplace.proof -/
theorem laplace (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hc : c ∈ Ioo a b) (hm : ∀ t ∈ Icc a b, t ≠ c → f t < f c)
    (hd : ContDiffAt ℝ 2 f c) (hn : iteratedDeriv 2 f c < 0) :
    Tendsto (fun L : ℝ => √L * exp (-L * f c) *
      ∫ t in Icc a b, g t * exp (L * f t)) atTop
      (𝓝 (g c * √(2*π/|iteratedDeriv 2 f c|))) := by
  have hc' := Icc_mem_nhds hc.1 hc.2
  have localMax : IsLocalMax f c := by
    filter_upwards [hc'] with t ht
    rcases eq_or_ne t c with rfl|h
    · exact le_rfl
    · exact (hm t ht h).le
  have ht := taylor hd localMax
  let k := |iteratedDeriv 2 f c|
  have hk : 0 < k := abs_pos.mpr hn.ne
  have he : coeff f c c = -(k/2) := by simp [coeff, k, abs_of_neg hn]; ring
  obtain ⟨d,hd',hb⟩ := Metric.eventually_nhds_iff.mp
    (Eventually.and (show ∀ᶠ t in 𝓝 c, t ∈ Icc a b from hc')
      (ht.eventually (gt_mem_nhds (show coeff f c c < -(k/4) by rw [he]; linarith))))
  let S := Metric.ball c d
  have sub : S ⊆ Icc a b := fun _ h => (hb h).1
  have hs : S ∈ 𝓝 c := Metric.ball_mem_nhds _ hd'
  have farSet : IsCompact (Icc a b \ S) := isCompact_Icc.diff Metric.isOpen_ball
  have incl : Icc a b \ S ⊆ Icc a b := sdiff_subset
  have hfar := far (c := c) farSet (hf.mono incl) (hg.mono incl)
    (fun t h => hm t h.1 (fun e => h.2 (e.symm ▸ mem_of_mem_nhds hs)))
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMaxOn ⟨c, mem_of_mem_nhds hc'⟩ hg.norm
  have hnear := near Metric.isOpen_ball.measurableSet hs (hf.mono sub) (hg.mono sub) ht
    (M := ‖g y‖) (fun _ h => hy (sub h)) hk he (fun _ h => (hb h).2.le)
  have H := hfar.add hnear
  rw [zero_add] at H
  apply H.congr
  intro L
  have hi : IntegrableOn (W f g c L) (Icc a b) :=
    (show ContinuousOn (W f g c L) (Icc a b) by unfold W; fun_prop).integrableOn_Icc
  rw [← mul_add, ← setIntegral_union disjoint_sdiff_left Metric.isOpen_ball.measurableSet
    (hi.mono_set incl) (hi.mono_set sub), sdiff_union_of_subset sub, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _
  simp only [W, mul_left_comm (exp _) (g t), ← exp_add]
  ring_nf
end
end Arche.Lessons.Asymptotics.Laplace

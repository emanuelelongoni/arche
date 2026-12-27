import Arche.Lessons.Astra.AnaEndsTwoEnds2.AngleBase

noncomputable section
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Angle
open Set Filter Real Topology MeasureTheory intervalIntegral
variable {a b A : ℝ} {p q w : ℝ → ℝ} {θ : ℝ → ℝ → ℝ} (h : Family a b A p q w θ)

private lemma secant (x y : ℝ) :
    sin (x+y) * sinc (x-y) * (x-y) = sin x ^ 2 - sin y ^ 2 := by
  by_cases he : x = y
  · simp [he]
  rw [mul_assoc, sinc_of_ne_zero (sub_ne_zero.mpr he), div_mul_cancel₀ _ (sub_ne_zero.mpr he),
    sin_add, sin_sub, ← sq_sub_sq, mul_pow, mul_pow, cos_sq', cos_sq']
  ring

include h

/-- Step 3. With the first parameter fixed the divided difference at the
right endpoint is positive and bounded independently of the second. -/
theorem parameter (l : ℝ) :
    ∃ C : ℝ, ∀ r : ℝ, ∃ d : ℝ, 0 < d ∧ d ≤ C ∧ θ r b - θ l b = (r - l) * d := by
  let g x := l * w x - q x - 1 / p x
  have cg : ContinuousOn g (Icc a b) :=
    ((continuousOn_const.mul h.cw).sub h.cq).sub
      (continuousOn_const.div h.cp (fun t ht => (h.pp t ht).ne'))
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn cg
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn h.cw
  have G0 := (norm_nonneg _).trans (hG a (left_mem_Icc.mpr h.ab.le))
  refine ⟨exp (G * (b-a)) * W * (b-a), fun r => ?_⟩
  let m x := g x * sin (θ r x + θ l x) * sinc (θ r x - θ l x)
  let j x := ∫ t in x..b, m t
  let f x := exp (j x) * w x * sin (θ r x) ^ 2
  have cl := cont h l
  have cr := cont h r
  have cm : ContinuousOn m (Icc a b) :=
    (cg.mul (continuous_sin.comp_continuousOn (cr.add cl))).mul (continuous_sinc.comp_continuousOn (cr.sub cl))
  have cj : ContinuousOn j (Icc a b) := by
    have ci : IntegrableOn m (uIcc a b) volume := by
      rw [uIcc_of_le h.ab.le]; exact cm.integrableOn_Icc
    simpa [uIcc_of_le h.ab.le, j] using continuousOn_primitive_interval_left ci
  have cf : ContinuousOn f (Icc a b) := ((continuous_exp.comp_continuousOn cj).mul h.cw).mul ((continuous_sin.comp_continuousOn cr).pow 2)
  refine ⟨∫ t in a..b, f t, ?_, ?_, ?_⟩
  · obtain ⟨x,hx,hxs⟩ := witness h r
    have hp (t) (ht : t ∈ Icc a b) := h.pw t ht
    have pos := integral_lt_integral_of_continuousOn_of_le_of_exists_lt h.ab
      (continuousOn_const (c := (0:ℝ))) cf
      (fun t ht => mul_nonneg (mul_pos (exp_pos _) (hp t (Ioc_subset_Icc_self ht))).le
        (sq_nonneg _)) ⟨x, Ioo_subset_Icc_self hx,
        mul_pos (mul_pos (exp_pos _) (hp x (Ioo_subset_Icc_self hx))) (sq_pos_of_pos hxs)⟩
    simpa using pos
  · have bd (t) (ht : t ∈ Icc a b) : j t ≤ G * (b-a) := by
      have hn : ‖j t‖ ≤ G * |b-t| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        rw [uIoc_of_le ht.2]
        intro x hx
        simp only [m, Real.norm_eq_abs, abs_mul]
        have hu := hG x ⟨ht.1.trans hx.1.le, hx.2⟩
        rw [Real.norm_eq_abs] at hu
        exact (mul_le_of_le_one_right (by positivity) (abs_sinc_le_one _)).trans
          ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hu)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hn
      exact (le_abs_self _).trans (hn.trans (mul_le_mul_of_nonneg_left
        (sub_le_sub_left ht.1 _) G0))
    have hn : ‖∫ t in a..b, f t‖ ≤ exp (G * (b-a)) * W * |b-a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      rw [uIoc_of_le h.ab.le]
      intro t ht
      have H := Ioc_subset_Icc_self ht
      simp only [f, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _),
        abs_of_nonneg (sq_nonneg (sin (θ r t)))]
      exact (mul_le_of_le_one_right (by positivity) (sin_sq_le_one _)).trans
        (mul_le_mul (exp_le_exp.mpr (bd t H)) (hW t H) (abs_nonneg _) (exp_pos _).le)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h.ab.le)] at hn
    exact (le_abs_self _).trans hn
  · let F x := exp (j x) * (θ r x - θ l x)
    have cF : ContinuousOn F (Icc a b) := (continuous_exp.comp_continuousOn cj).mul (cr.sub cl)
    have der (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt F ((r-l) * f x) x := by
      have dj : HasDerivAt j (-m x) x :=
        integral_hasDerivAt_left
          ((cm.mono (Icc_subset_Icc hx.1.le le_rfl)).intervalIntegrable_of_Icc hx.2.le)
          ((cm.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
          (cm.continuousAt (Icc_mem_nhds hx.1 hx.2))
      have d (s : ℝ) := (h.ode s x (Ioo_subset_Icc_self hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
      convert dj.exp.mul ((d r).sub (d l)) using 1
      simp only [Pi.sub_apply, m, g, f, cos_sq']
      have e := secant (θ r x) (θ l x)
      linear_combination exp (j x) * (l * w x - q x - 1 / p x) * e
    have ee := integral_eq_sub_of_hasDerivAt_of_le h.ab.le cF der
      ((continuousOn_const.mul cf).intervalIntegrable_of_Icc h.ab.le)
    rw [intervalIntegral.integral_const_mul] at ee
    simpa [F, j, h.start] using ee.symm


theorem increasing : StrictMono (fun l => θ l b) := by
  intro l r hlr
  obtain ⟨_, hd⟩ := parameter h l
  obtain ⟨d,dp,_,e⟩ := hd r
  exact sub_pos.mp (e.symm ▸ mul_pos (sub_pos.mpr hlr) dp : 0 < θ r b - θ l b)

theorem continuous : Continuous (fun l => θ l b) := by
  rw [continuous_iff_continuousAt]
  intro l
  obtain ⟨C,hd⟩ := parameter h l
  have lim : Tendsto (fun r => |r-l| * C) (𝓝 l) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun r => r) (𝓝 l) (𝓝 l)).sub_const l).abs.mul_const C
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) lim)
  obtain ⟨d,dp,dc,e⟩ := hd r
  rw [Real.dist_eq, e, abs_mul, abs_of_pos dp]
  exact mul_le_mul_of_nonneg_left dc (abs_nonneg _)

end Arche.Lessons.Astra.AnaEndsTwoEnds2.Angle

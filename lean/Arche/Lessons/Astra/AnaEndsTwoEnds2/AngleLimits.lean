import Arche.Lessons.Astra.AnaEndsTwoEnds2.AngleBase

noncomputable section
namespace Arche.Lessons.Astra.AnaEndsTwoEnds2.Angle
open Set Filter Real Topology MeasureTheory intervalIntegral
variable {a b A : ℝ} {p q w : ℝ → ℝ} {θ : ℝ → ℝ → ℝ} (h : Family a b A p q w θ)

private def invSpeed (d : ℝ) (n : ℕ) (z : ℝ) := 1 / (d + n * sin z ^ 2)

private theorem invCont {d : ℝ} (hd : 0 < d) (n : ℕ) : Continuous (invSpeed d n) :=
  continuous_const.div (continuous_const.add (continuous_const.mul
    (continuous_sin.pow 2))) (by intro z; change d + n * sin z ^ 2 ≠ 0; positivity)

/-- The time needed to cover any fixed interval of angles tends to zero.
Here dominated convergence replaces the explicit integral over a half turn. -/
private theorem short {d : ℝ} (hd : 0 < d) (R : ℝ) (AR : A ≤ R) :
    Tendsto (fun n => ∫ z in A..R, invSpeed d n z) atTop (𝓝 0) := by
  simp only [integral_of_le AR]
  have ev : ∀ᵐ z ∂volume.restrict (Ioc A R), sin z ≠ 0 := by
    filter_upwards [(Set.countable_range (fun k : ℤ => k * π)).ae_notMem
      (volume.restrict (Ioc A R))] with z hz
    exact fun e => hz (sin_eq_zero_iff.mp e)
  have lim : ∀ᵐ z ∂volume.restrict (Ioc A R),
      Tendsto (fun n => invSpeed d n z) atTop (𝓝 ((fun _ : ℝ => (0:ℝ)) z)) := by
    filter_upwards [ev] with z hz
    exact (tendsto_const_nhds.add_atTop
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_ne_zero hz))).const_div_atTop _
  have bound (n) : ∀ᵐ z ∂volume.restrict (Ioc A R), ‖invSpeed d n z‖ ≤ 1 / d := by
    refine Eventually.of_forall fun z => ?_
    unfold invSpeed
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hd (le_add_of_nonneg_right (by positivity))
  simpa using MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioc A R)) (F := invSpeed d) (f := fun _ => (0:ℝ))
    (fun _ => 1/d) (fun n => (invCont hd n).aestronglyMeasurable)
    (integrable_const _) bound lim

include h

theorem high : Tendsto (fun l => θ l b) atTop atTop := by
  refine tendsto_atTop.2 fun L => ?_
  let R := max A L
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.ab.le)
    (show ContinuousOn (fun t => 1 / p t) (Icc a b) from
      continuousOn_const.div h.cp (fun t ht => (h.pp t ht).ne'))
  let d := 1 / p x
  have hd : 0 < d := one_div_pos.mpr (h.pp x hx)
  obtain ⟨n,hn⟩ := ((short hd R (le_max_left A L)).eventually
    (gt_mem_nhds (sub_pos.mpr h.ab))).exists
  have c : ContinuousOn (fun t => (d + n + q t) / w t) (Icc a b) :=
    (continuousOn_const.add h.cq).div h.cw (fun t ht => (h.pw t ht).ne')
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.ab.le) c
  filter_upwards [eventually_ge_atTop ((d + n + q y) / w y)] with l hl
  let T z := ∫ t in A..z, invSpeed d n t
  have dt (z) : HasDerivAt T (invSpeed d n z) z :=
    integral_hasDerivAt_right ((invCont hd n).intervalIntegrable _ _)
      (invCont hd n).aestronglyMeasurable.stronglyMeasurableAtFilter
      (invCont hd n).continuousAt
  let speed t := cos (θ l t) ^ 2 / p t + (l * w t - q t) * sin (θ l t) ^ 2
  have der (t) (ht : t ∈ Ioo a b) : HasDerivAt (fun u => T (θ l u))
      (invSpeed d n (θ l t) * speed t) t :=
    (dt _).comp t ((h.ode l t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have ct : Continuous T := continuous_iff_continuousAt.mpr fun z => (dt z).continuousAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ h.ab
    (ct.comp_continuousOn (cont h l)) der
  have hti := Ioo_subset_Icc_self ht
  have low : d + n ≤ l * w t - q t :=
    le_sub_iff_add_le.mpr ((div_le_iff₀ (h.pw t hti)).mp ((hmax hti).trans hl))
  have val : d + n * sin (θ l t) ^ 2 ≤ speed t := by
    calc
      _ = d * cos (θ l t) ^ 2 + (d + n) * sin (θ l t) ^ 2 := by rw [cos_sq']; ring
      _ ≤ (1 / p t) * cos (θ l t) ^ 2 + (l * w t - q t) * sin (θ l t) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right (hmin hti) (sq_nonneg _))
          (mul_le_mul_of_nonneg_right low (sq_nonneg _))
      _ = _ := by unfold speed; ring
  have one : 1 ≤ invSpeed d n (θ l t) * speed t := by
    rw [invSpeed, one_div, inv_mul_eq_div]
    exact (one_le_div (by positivity)).mpr val
  have ta : (T ∘ θ l) a = 0 := by simp [T, h.start]
  rw [he, ta, sub_zero] at one
  have time := (le_div_iff₀ (sub_pos.mpr h.ab)).mp one
  by_contra! bad
  have tm : Monotone T := monotone_of_deriv_nonneg
    (fun z => (dt z).differentiableAt) (fun z => by rw [(dt z).deriv, invSpeed]; positivity)
  exact (not_lt_of_ge ((one_mul (b-a)) ▸ (time.trans
    (tm (show θ l b ≤ R from bad.le.trans (le_max_right A L)))))) hn

/-- Step 5. The barrier descends from π−ε to ε. On its compact range the
sine stays strictly positive, so the slope of the angle at any contact
eventually lies strictly below the barrier slope. -/
theorem low : Tendsto (fun l => θ l b) atBot (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun z hz => Eventually.of_forall fun l =>
    hz.trans (positive h l ⟨h.ab, le_rfl⟩), fun z hz => ?_⟩
  obtain ⟨ε, ep, es⟩ := exists_between (lt_min hz
    (lt_min (sub_pos.mpr h.ha.2) (half_pos pi_pos)))
  obtain ⟨ez, eA, eπ⟩ := show ε < z ∧ ε < π-A ∧ ε < π/2 by simpa using es
  let k := (π-2*ε)/(b-a)
  let g (x : ℝ) := π-ε-k*(x-a)
  have kp : 0 < k := div_pos (by linarith) (sub_pos.mpr h.ab)
  have ek : k * (b-a) = π-2*ε := div_mul_cancel₀ _ (sub_pos.mpr h.ab).ne'
  have dg (x : ℝ) : HasDerivAt g (-k) x := by
    simpa [g] using (((hasDerivAt_id' x).sub_const a).const_mul k).const_sub (π-ε)
  have cg : ContinuousOn g (Icc a b) := fun t _ => (dg t).continuousAt.continuousWithinAt
  have sp (t : ℝ) (ht : t ∈ Icc a b) : 0 < sin (g t) := by
    unfold g
    apply sin_pos_of_pos_of_lt_pi
    · nlinarith [ht.2]
    · nlinarith [ht.1]
  let r (x : ℝ) := (-k - cos (g x)^2 / p x + q x * sin (g x)^2) / (w x * sin (g x)^2)
  have cs := (continuous_sin.comp_continuousOn cg).pow 2
  have cc := (continuous_cos.comp_continuousOn cg).pow 2
  have cr : ContinuousOn r (Icc a b) :=
    ((continuousOn_const.sub (cc.div h.cp fun t ht => (h.pp t ht).ne')).add
      (h.cq.mul cs)).div (h.cw.mul cs) fun t ht =>
        (mul_pos (h.pw t ht) (sq_pos_of_pos (sp t ht))).ne'
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.ab.le) cr
  filter_upwards [eventually_lt_atBot (r t)] with l hl
  have start : θ l a ≤ g a := by rw [h.start]; unfold g; linarith
  have bound : θ l b ≤ g b := by
    refine image_le_of_deriv_right_lt_deriv_boundary (cont h l)
      (fun x hx => (h.ode l x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hx)) start dg ?_ (right_mem_Icc.mpr h.ab.le)
    intro x hx e
    have H := Ico_subset_Icc_self hx
    have ltx := (lt_div_iff₀ (mul_pos (h.pw x H) (sq_pos_of_pos (sp x H)))).mp
      (hl.trans_le (hm H))
    rw [e]
    linarith
  exact bound.trans_lt (by unfold g; linarith)

end Arche.Lessons.Astra.AnaEndsTwoEnds2.Angle

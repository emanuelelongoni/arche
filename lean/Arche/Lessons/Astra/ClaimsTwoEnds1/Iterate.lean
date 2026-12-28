import Arche.Lessons.Astra.ClaimsTwoEnds1.Jacobi

namespace Arche.Lessons.Astra.ClaimsTwoEnds1.Iterate
noncomputable section
open Set MeasureTheory Filter Jacobi
open scoped Topology Interval

abbrev F := ℝ → ℝ
variable {p w f g d : F} {L : ℕ → ℝ} {u du : ℕ → F}

/-- The equilibrium shape g under the load w*f, with slope d. -/
structure Push (p w f g d : F) : Prop where
  left : g 0 = 0
  right : g 1 = 0
  diff : ∀ x ∈ I, HasDerivWithinAt g (d x) I x
  ode : ∀ x ∈ I, HasDerivWithinAt (fun t => p t * d t) (-(w x * f x)) I x

private lemma Push.shape (h : Push p w f g d) (r : Rope p w) : Shape g := by
  have cf : ContinuousOn (fun t => p t * d t) I :=
    fun t ht => (h.ode t ht).continuousWithinAt
  have cd : ContinuousOn d I := (cf.div r.cp (fun x hx => (r.pp x hx).ne')).congr
    fun x hx => (mul_div_cancel_left₀ (d x) (r.pp x hx).ne').symm
  exact ⟨h.left,h.right,(smooth_of_slope h.diff cd).exists_lipschitzOnWith
    (by decide) (convex_Icc _ _) isCompact_Icc⟩

private lemma Push.green (h : Push p w f g d) (r : Rope p w)
    (cf : ContinuousOn f I) {y : F} (hy : Shape y) :
    energy p g y = mass w f y := by
  have ac : AbsolutelyContinuousOnInterval (fun t => p t * d t) 0 1 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [Jacobi.unit]
    exact smooth_of_slope h.ode (r.cw.mul cf).neg
  have eq : energy p g y = ∫ x in (0:ℝ)..1, p x * d x * deriv y x := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_lt zero_lt_one]
    intro x hx
    dsimp
    rw [((h.diff x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
  rw [eq,ac.integral_mul_deriv_eq_deriv_mul hy.ac,hy.left,hy.right,mul_zero,mul_zero,
    sub_zero,zero_sub,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_lt zero_lt_one]
  intro x hx
  dsimp
  rw [((h.ode x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
  ring

private lemma point_bound (r : Rope p w) :
    ∃ c : ℝ, 0 < c ∧ ∀ g, Shape g → ∀ x ∈ I, c * g x ^ 2 ≤ energy p g g := by
  obtain ⟨a,ha,ma⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) r.cp
  have pa := r.pp a ha
  refine ⟨p a,pa,fun g hg x hx => ?_⟩
  have sub : uIcc (0:ℝ) x ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hx.1,Jacobi.unit]
    exact Icc_subset_Icc le_rfl hx.2
  have ac := hg.ac.mono sub
  have int := energy_int r hg hg
  have nn : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] (fun t => p t * deriv g t * deriv g t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change 0 ≤ p t * deriv g t * deriv g t
    rw [mul_assoc]
    exact mul_nonneg (r.pp t (Ioc_subset_Icc_self ht)).le (mul_self_nonneg _)
  have i₁ := ac.intervalIntegrable_deriv.const_mul (2 * p a * g x)
  have i₂ : IntervalIntegrable (fun _ => p a * g x ^ 2) volume 0 x := intervalIntegrable_const
  have est := intervalIntegral.integral_mono_on hx.1 (i₁.sub i₂) (int.mono_set sub) (by
    intro t ht
    have low : p a ≤ p t := ma (show t ∈ I from ⟨ht.1,ht.2.trans hx.2⟩)
    change 2 * p a * g x * deriv g t - p a * g x ^ 2 ≤ p t * deriv g t * deriv g t
    nlinarith only [mul_nonneg (sub_nonneg.mpr low) (sq_nonneg (deriv g t)),
      mul_nonneg pa.le (sq_nonneg (deriv g t - g x))])
  rw [intervalIntegral.integral_sub i₁ i₂,intervalIntegral.integral_const_mul,
    ac.integral_deriv_eq_sub,hg.left,sub_zero,intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at est
  apply le_trans _ (est.trans (intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 nn int))
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (mul_nonneg pa.le (sq_nonneg (g x)))]

private lemma no_zero (t : Tones p w L u du) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    u 0 x ≠ 0 := by
  obtain ⟨z,hz⟩ := t.zeros 0
  intro e
  obtain ⟨i,_⟩ := (hz x hx).mp e
  exact Fin.elim0 i

private lemma first (r : Rope p w) (t : Tones p w L u du)
    (cf : ContinuousOn f I) (pos : ∀ x ∈ I, 0 ≤ f x) (ne : ∃ x ∈ I, f x ≠ 0) :
    mass w f (u 0) ≠ 0 := by
  have int := show ∃ x ∈ Ioo (0:ℝ) 1, f x ≠ 0 from by
    by_contra! h
    obtain ⟨x,hx,n⟩ := ne
    have eq : EqOn f (fun _ => 0) (Ioo 0 1) := fun y hy => h y hy
    exact n ((eq.of_subset_closure cf continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo zero_ne_one])) hx)
  obtain ⟨x,hx,nx⟩ := int
  have ix := Ioo_subset_Icc_self hx
  have cu := (t.mode 0).cont
  have sign (y) (hy : y ∈ Ioo (0:ℝ) 1) : 0 < u 0 x * u 0 y := by
    by_contra! e
    obtain ⟨s,hs,g⟩ := isPreconnected_Ioo.intermediate_value hy hx
      ((cu.mono Ioo_subset_Icc_self).const_mul (u 0 x))
      (show (0:ℝ) ∈ Icc (u 0 x * u 0 y) (u 0 x * u 0 x) from ⟨e,mul_self_nonneg _⟩)
    exact mul_ne_zero (no_zero t hx) (no_zero t hs) g
  have good : 0 < u 0 x * mass w f (u 0) := by
    rw [mass,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_pos zero_lt_one (((r.cw.mul cf).mul cu).const_mul _)
    · intro y hy
      rcases hy.2.eq_or_lt with e|e
      · simp [e,(t.mode 0).right]
      have iy := Ioc_subset_Icc_self hy
      rw [mul_left_comm]
      exact mul_nonneg (mul_nonneg (r.pw y iy).le (pos y iy)) (sign y ⟨hy.1,e⟩).le
    · refine ⟨x,ix,?_⟩
      rw [mul_left_comm]
      exact mul_pos (mul_pos (r.pw x ix) ((pos x ix).lt_of_ne nx.symm)) (sign x hx)
  exact right_ne_zero_of_mul good.ne'

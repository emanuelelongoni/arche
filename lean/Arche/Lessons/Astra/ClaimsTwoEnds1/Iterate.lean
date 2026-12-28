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
      simp only [Pi.mul_apply]
      rw [mul_left_comm]
      exact mul_nonneg (mul_nonneg (r.pw y iy).le (pos y iy)) (sign y ⟨hy.1,e⟩).le
    · refine ⟨x,ix,?_⟩
      simp only [Pi.mul_apply]
      rw [mul_left_comm]
      exact mul_pos (mul_pos (r.pw x ix) ((pos x ix).lt_of_ne nx.symm)) (sign x hx)
  exact right_ne_zero_of_mul good.ne'

private lemma gap (r : Rope p w) (t : Tones p w L u du) (hf : Shape f)
    (orth : mass w f (u 0) = 0) : L 1 * mass w f f ≤ energy p f f := by
  have eq : residual w u f 1 = f := by
    ext x
    simp [Jacobi.residual,mix,orth]
  simpa only [eq] using (every_shape r t hf 1).1

private lemma young (r : Rope p w) (hf : Shape f) (hg : Shape g) :
    2 * mass w f g ≤ mass w f f + mass w g g := by
  have nn : 0 ≤ mass w (f - g) (f - g) := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro x hx
    rw [mul_assoc]
    exact mul_nonneg (r.pw x hx).le (mul_self_nonneg _)
  rw [r.mass_form.sub hf hg (hf.sub hg),mass_comm w f (f-g),mass_comm w g (f-g),
    r.mass_form.sub hf hg hf,r.mass_form.sub hf hg hg,mass_comm w g f] at nn
  linarith

private lemma decay (r : Rope p w) (t : Tones p w L u du) (y : ℕ → F)
    (s : ∀ k, Shape (y k)) (orth : ∀ k, mass w (y k) (u 0) = 0)
    (step : ∀ k, energy p (y (k+1)) (y (k+1)) = L 0 * mass w (y k) (y (k+1)))
    (x : ℝ) (hx : x ∈ I) : Tendsto (fun k => y k x) atTop (𝓝 0) := by
  let E := fun k => energy p (y k) (y k)
  let q := L 0 / (2 * L 1 - L 0)
  have pl := t.pos 0
  have lt : L 0 < L 1 := t.strict zero_lt_one
  have den : 0 < 2 * L 1 - L 0 := by linarith
  have nn : 0 ≤ q := (div_pos pl den).le
  have small : q < 1 := (div_lt_one den).mpr (by linarith)
  have est (k : ℕ) : E (k+1) ≤ q * E k := by
    have H : L 1 * (2 * mass w (y k) (y (k+1))) ≤ E k + E (k+1) := by
      apply (mul_le_mul_of_nonneg_left (young r (s k) (s (k+1))) (t.pos 1).le).trans
      rw [mul_add]
      exact add_le_add (gap r t (s k) (orth k)) (gap r t (s (k+1)) (orth (k+1)))
    have st : E (k+1) = L 0 * mass w (y k) (y (k+1)) := step k
    unfold q
    rw [div_mul_eq_mul_div,le_div_iff₀ den]
    linarith only [mul_le_mul_of_nonneg_left H pl.le,congrArg (fun z => 2 * L 1 * z) st]
  have geom (k : ℕ) : E k ≤ q ^ k * E 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact (est k).trans (mul_le_mul_of_nonneg_left ih nn)
  obtain ⟨c,pc,point⟩ := point_bound r
  have lim : Tendsto (fun k : ℕ => q ^ k * E 0 / c) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one nn small).mul_const (E 0)).div_const c
  have sq : Tendsto (fun k => y k x ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun k => sq_nonneg _) (fun k => ?_)
    exact (le_div_iff₀ pc).mpr (by rw [mul_comm]; exact (point _ (s k) x hx).trans (geom k))
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero,Function.comp_def] using sq.sqrt

/-- For any continuous initial load factor the scaled
    solutions converge pointwise to the first component, including at the ends. -/
theorem scaled (r : Rope p w) (t : Tones p w L u du) {f d : ℕ → F}
    (cf : ContinuousOn (f 0) I) (push : ∀ k, Push p w (f k) (f (k+1)) (d k))
    (x : ℝ) (hx : x ∈ I) :
    Tendsto (fun k => L 0 ^ k * f k x) atTop (𝓝 (mass w (f 0) (u 0) * u 0 x)) := by
  let c := mass w (f 0) (u 0)
  let y := fun k : ℕ => (L 0 ^ (k+1)) • f (k+1) - c • u 0
  have su := t.shape r 0
  have sf (k) := (push k).shape r
  have cont (k) : ContinuousOn (f k) I := by
    cases k with
    | zero => exact cf
    | succ k => exact (sf k).cont
  have share (k : ℕ) : L 0 ^ k * mass w (f k) (u 0) = c := by
    induction k with
    | zero => simp [c]
    | succ k ih =>
      rw [← (push k).green r (cont k) su,energy_comm,(t.mode 0).green r (sf k),
        mass_comm w (u 0)] at ih
      rw [pow_succ,mul_assoc]
      exact ih
  have sy (k) : Shape (y k) := ((sf k).smul _).sub (su.smul c)
  have orth (k) : mass w (y k) (u 0) = 0 := by
    unfold y
    rw [r.mass_form.sub ((sf k).smul _) (su.smul c) su,
      r.mass_form.smul _ (sf k) su,r.mass_form.smul c su su,t.norm,share]
    ring
  have step (k : ℕ) : energy p (y (k+1)) (y (k+1)) = L 0 * mass w (y k) (y (k+1)) := by
    have H := sy (k+1)
    rw [r.energy_form.sub ((sf (k+1)).smul (L 0 ^ (k+1+1))) (su.smul c) H,
      r.energy_form.smul _ (sf (k+1)) H,r.energy_form.smul c su H,
      (push (k+1)).green r (cont (k+1)) H,(t.mode 0).green r H,
      r.mass_form.sub ((sf k).smul (L 0 ^ (k+1))) (su.smul c) H,
      r.mass_form.smul _ (sf k) H,r.mass_form.smul c su H,pow_succ (L 0) (k+1)]
    ring
  apply (tendsto_add_atTop_iff_nat 1).mp
  have lim := (decay r t y sy orth step x hx).add_const (c * u 0 x)
  simpa only [y,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_add_cancel,zero_add] using lim

/-- Jacobi.Tones uses zero-based indexing, so L 0 is the lowest tone. -/
theorem rope_calculates (r : Rope p w) (t : Tones p w L u du) {f d : ℕ → F}
    (cf : ContinuousOn (f 0) I) (pos : ∀ x ∈ I, 0 ≤ f 0 x) (ne : ∃ x ∈ I, f 0 x ≠ 0)
    (push : ∀ k, Push p w (f k) (f (k+1)) (d k)) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun k => f k x / f (k+1) x) atTop (𝓝 (L 0)) := by
  have nz := mul_ne_zero (first r t cf pos ne) (no_zero t hx)
  have h := scaled r t cf push x (Ioo_subset_Icc_self hx)
  have s := (tendsto_add_atTop_iff_nat 1).mpr h
  have lim := (h.div s nz).const_mul (L 0)
  rw [div_self nz,mul_one] at lim
  apply lim.congr'
  filter_upwards with k
  change L 0 * (L 0 ^ k * f k x / (L 0 ^ (k+1) * f (k+1) x)) = _
  rw [pow_succ',← mul_div_assoc,← mul_assoc,
    mul_div_mul_left _ _ (mul_ne_zero (t.pos 0).ne' (pow_ne_zero _ (t.pos 0).ne'))]

end
end Arche.Lessons.Astra.ClaimsTwoEnds1.Iterate

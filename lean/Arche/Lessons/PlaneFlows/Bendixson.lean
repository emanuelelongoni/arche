import Arche.Lessons.PlaneFlows.Inside

/-! Certificate of `ana.plane-flows.bendixson.proof`. The plane is `ℂ`. -/

open Set Filter Topology Metric Complex MeasureTheory
namespace Arche.Lessons.PlaneFlows.Bendixson
open Inside

/-- `h = ∂(b f₁)/∂x₁ + ∂(b f₂)/∂x₂`. -/
noncomputable def weighted (b : ℂ → ℝ) (f : ℂ → ℂ) : ℂ → ℝ := divergence fun z => (b z : ℂ) * f z

/-- `h` does not change its sign on `U` and is not zero everywhere on any nonempty open subset. -/
def OneSign (h : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ((∀ z ∈ U, 0 ≤ h z) ∨ ∀ z ∈ U, h z ≤ 0) ∧
    ∀ O : Set ℂ, IsOpen O → O.Nonempty → O ⊆ U → ∃ z ∈ O, h z ≠ 0

variable {f : ℂ → ℂ} {b : ℂ → ℝ} {U : Set ℂ}

lemma smooth_mul (hf : ContDiffOn ℝ 1 f U) (hb : ContDiffOn ℝ 1 b U) :
    ContDiffOn ℝ 1 (fun z => (b z : ℂ) * f z) U :=
  (ofRealCLM.contDiff.comp_contDiffOn hb).mul hf

/-- The divergence of a continuously differentiable field is continuous. -/
lemma cont_div (hU : IsOpen U) {F : ℂ → ℂ} (hF : ContDiffOn ℝ 1 F U) :
    ContinuousOn (divergence F) U := by
  have := hF.continuousOn_fderiv_of_isOpen hU le_rfl
  unfold divergence
  exact (continuous_re.comp_continuousOn (this.clm_apply continuousOn_const)).add
    (continuous_im.comp_continuousOn (this.clm_apply continuousOn_const))

/-- Step 1: the integral of `h` over the inside is zero, because `b f` is tangent to the orbit. -/
lemma no_flux (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hb : ContDiffOn ℝ 1 b U) {x : ℝ → ℂ}
    {P : ℝ} (hx : IsSol f U x univ) (nc : ∃ s t, x s ≠ x t) (hP : IsPeriod x P)
    (sub : insideOf x P ⊆ U) : IsOpen (insideOf x P) ∧ (insideOf x P).Nonempty ∧
      IntegrableOn (weighted b f) (insideOf x P) ∧ ∫ z in insideOf x P, weighted b f z = 0 := by
  obtain ⟨ε, hε, -, D, -, rfl, oD, -, nD, -, fl, -⟩ := (inside hU hf).1 x P hx nc hP
  obtain ⟨i, e⟩ := fl U _ hU (union_subset sub (by rintro _ ⟨t, rfl⟩; exact (hx t trivial).1))
    (smooth_mul hf hb)
  refine ⟨oD, nD, i, ?_⟩
  have z : ∫ t in (0:ℝ)..P, (((b (x t) : ℂ) * f (x t)).re * (deriv x t).im -
      ((b (x t) : ℂ) * f (x t)).im * (deriv x t).re) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)), intervalIntegral.integral_zero]
    intro t _
    simp only [(hx.hasDerivAt (t := t) univ_mem).deriv, re_ofReal_mul, im_ofReal_mul]
    ring
  rw [z] at e
  have : (ε:ℝ) ≠ 0 := by rcases hε with rfl | rfl <;> simp
  exact (mul_eq_zero.1 e.symm).resolve_left this

/-- Step 2, part (a). -/
lemma no_orbit (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hb : ContDiffOn ℝ 1 b U)
    (hh : OneSign (weighted b f) U) {x : ℝ → ℂ} {P : ℝ} (hx : IsSol f U x univ)
    (nc : ∃ s t, x s ≠ x t) (hP : IsPeriod x P) : ¬ insideOf x P ⊆ U := by
  intro sub
  obtain ⟨oD, nD, i, e⟩ := no_flux hU hf hb hx nc hP sub
  have c := (cont_div hU (smooth_mul hf hb)).mono sub
  obtain ⟨z, hz, hne⟩ := hh.2 _ oD nD sub
  -- a continuous function of one sign with integral zero is zero
  have key {g : ℂ → ℝ} (cg : ContinuousOn g (insideOf x P)) (ig : IntegrableOn g (insideOf x P))
      (pos : ∀ z ∈ insideOf x P, 0 ≤ g z) (h0 : ∫ z in insideOf x P, g z = 0) :
      g z = 0 := by
    have ae := (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem oD.measurableSet).mono pos) ig).1 h0
    exact Measure.eqOn_open_of_ae_eq ae oD cg continuousOn_const hz
  rcases hh.1 with hs | hs
  · exact hne (key c i (fun z hz => hs z (sub hz)) e)
  · have := key c.neg i.neg (fun z hz => neg_nonneg.2 (hs z (sub hz))) (by
      simp only [Pi.neg_apply]; rw [integral_neg, neg_eq_zero]; exact e)
    exact hne (neg_eq_zero.1 this)

/-- The divergence from derivatives along the two axes. -/
lemma divergence_eq {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℝ F z) {a c : ℝ}
    (h1 : HasDerivAt (fun s : ℝ => (F (z + s)).re) a 0)
    (h2 : HasDerivAt (fun s : ℝ => (F (z + s * I)).im) c 0) : divergence F z = a + c := by
  have l1 : HasDerivAt (fun s : ℝ => z + (s:ℂ)) 1 0 := (hasDerivAt_id 0).ofReal_comp.const_add z
  have l2 : HasDerivAt (fun s : ℝ => z + (s:ℂ) * I) I 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const I).const_add z
  have d1 := HasFDerivAt.comp_hasDerivAt_of_eq 0 hF.hasFDerivAt l1 (by simp)
  have d2 := HasFDerivAt.comp_hasDerivAt_of_eq 0 hF.hasFDerivAt l2 (by simp)
  have e1 := (reCLM.hasFDerivAt.comp_hasDerivAt 0 d1).unique h1
  have e2 := (imCLM.hasFDerivAt.comp_hasDerivAt 0 d2).unique h2
  simp only [reCLM_apply, imCLM_apply] at e1 e2
  rw [divergence, e1, e2]

/-! ### The example -/

/-- The field `(-y + x(1-r²), x + y(1-r²))`. -/
noncomputable def f₀ (z : ℂ) : ℂ :=
  ⟨-z.im + z.re * (1 - (z.re^2 + z.im^2)), z.re + z.im * (1 - (z.re^2 + z.im^2))⟩

/-- The factor `1/r²`. -/
noncomputable def b₀ (z : ℂ) : ℝ := 1 / (z.re^2 + z.im^2)

lemma r2_ne {z : ℂ} (hz : z ∈ ({0}ᶜ : Set ℂ)) : z.re^2 + z.im^2 ≠ 0 := by
  have := normSq_pos.2 hz
  rw [normSq_apply] at this
  nlinarith

lemma smooth₀ : ContDiff ℝ 1 f₀ := by
  have h1 : ContDiff ℝ 1 (fun z : ℂ => z.re) := reCLM.contDiff
  have h2 : ContDiff ℝ 1 (fun z : ℂ => z.im) := imCLM.contDiff
  have e : f₀ = fun z => ((-z.im + z.re * (1 - (z.re^2 + z.im^2)) : ℝ) : ℂ) +
      ((z.re + z.im * (1 - (z.re^2 + z.im^2)) : ℝ) : ℂ) * I := by
    funext z; exact mk_eq_add_mul_I _ _
  rw [e]
  have a : ContDiff ℝ 1 fun z : ℂ => -z.im + z.re * (1 - (z.re^2 + z.im^2)) := by fun_prop
  have b : ContDiff ℝ 1 fun z : ℂ => z.re + z.im * (1 - (z.re^2 + z.im^2)) := by fun_prop
  exact (ofRealCLM.contDiff.comp a).add ((ofRealCLM.contDiff.comp b).mul contDiff_const)

lemma smooth_b₀ : ContDiffOn ℝ 1 b₀ {0}ᶜ := by
  have h1 : ContDiff ℝ 1 (fun z : ℂ => z.re) := reCLM.contDiff
  have h2 : ContDiff ℝ 1 (fun z : ℂ => z.im) := imCLM.contDiff
  exact contDiffOn_const.div (by fun_prop) fun z hz => r2_ne hz

lemma value₀ {z : ℂ} (hz : z ∈ ({0}ᶜ : Set ℂ)) : weighted b₀ f₀ z = -2 := by
  have n := r2_ne hz
  have o : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  have dF := ((smooth_mul smooth₀.contDiffOn smooth_b₀).contDiffAt (o.mem_nhds hz)).differentiableAt
    one_ne_zero
  have q1 : HasDerivAt (fun s : ℝ => z.re + s) 1 0 := (hasDerivAt_id 0).const_add _
  have q2 : HasDerivAt (fun s : ℝ => z.im + s) 1 0 := (hasDerivAt_id 0).const_add _
  have r1 : HasDerivAt (fun s : ℝ => (z.re + s)^2 + z.im^2) (2 * z.re) 0 := by
    refine ((q1.pow 2).add_const (z.im^2)).congr_deriv ?_; simp
  have r2 : HasDerivAt (fun s : ℝ => z.re^2 + (z.im + s)^2) (2 * z.im) 0 := by
    refine ((q2.pow 2).const_add (z.re^2)).congr_deriv ?_; simp
  have h1 := ((hasDerivAt_const (0:ℝ) (1:ℝ)).div r1 (by simpa using n)).mul
    ((q1.mul (r1.const_sub 1)).const_add (-z.im))
  have h2 := ((hasDerivAt_const (0:ℝ) (1:ℝ)).div r2 (by simpa using n)).mul
    ((q2.mul (r2.const_sub 1)).const_add z.re)
  rw [weighted, divergence_eq dF (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
    (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))]
  · simp
    field_simp
    ring
  · change ((b₀ (z + s) : ℂ) * f₀ (z + s)).re = _
    rw [re_ofReal_mul]; simp [f₀, b₀]
  · change ((b₀ (z + s * I) : ℂ) * f₀ (z + s * I)).im = _
    rw [im_ofReal_mul]; simp [f₀, b₀]

/-- `ana.plane-flows.bendixson.proof`: parts (a) and (b), and the example that shows that the
condition in (a) is needed. -/
theorem bendixson :
    (∀ (U : Set ℂ) (f : ℂ → ℂ) (b : ℂ → ℝ), IsOpen U → ContDiffOn ℝ 1 f U → ContDiffOn ℝ 1 b U →
      OneSign (weighted b f) U →
      (∀ (x : ℝ → ℂ) (P : ℝ), IsSol f U x univ → (∃ s t, x s ≠ x t) → IsPeriod x P →
        ¬ insideOf x P ⊆ U) ∧
      (UnboundedComponents Uᶜ → ∀ γ, ¬ ClosedOrbit f U γ)) ∧
    (ContDiffOn ℝ 1 f₀ {0}ᶜ ∧ ContDiffOn ℝ 1 b₀ {0}ᶜ ∧ (∀ z ∈ ({0}ᶜ : Set ℂ), weighted b₀ f₀ z = -2) ∧
      ∃ (x : ℝ → ℂ) (P : ℝ), IsSol f₀ {0}ᶜ x univ ∧ (∃ s t, x s ≠ x t) ∧ IsPeriod x P ∧
        range x = sphere 0 1 ∧ (0:ℂ) ∈ insideOf x P) := by
  refine ⟨fun U f b hU hf hb hh => ⟨fun x P hx nc hP => no_orbit hU hf hb hh hx nc hP, ?_⟩,
    smooth₀.contDiffOn, smooth_b₀, fun z hz => value₀ hz, ?_⟩
  · rintro hc _ ⟨x, hx, per, nc, rfl⟩
    obtain ⟨P, hP, -⟩ := hx.period hU hf per nc
    obtain ⟨ε, -, -, D, -, rfl, -, -, -, -, -, sub⟩ := (inside hU hf).1 x P hx nc hP
    exact no_orbit hU hf hb hh hx nc hP (sub hc)
  · let x := fun t : ℝ => exp (t * I)
    have re_ (t) : (x t).re = Real.cos t := exp_ofReal_mul_I_re t
    have im_ (t) : (x t).im = Real.sin t := exp_ofReal_mul_I_im t
    have fx (t) : f₀ (x t) = I * x t := by
      have := Real.sin_sq_add_cos_sq t
      have e : (x t).re^2 + (x t).im^2 = 1 := by rw [re_, im_]; linarith
      apply Complex.ext <;> simp [f₀, e]
    have dx (t) : HasDerivAt x (I * x t) t := by
      have h1 : HasDerivAt (fun t : ℝ => (t:ℂ) * I) (1 * I) t :=
        (hasDerivAt_id t).ofReal_comp.mul_const I
      exact h1.cexp.congr_deriv (by simp only [x]; ring)
    have hx : IsSol f₀ {0}ᶜ x univ := isSol_univ.2 fun t => ⟨exp_ne_zero _, by rw [fx]; exact dx t⟩
    have period : IsPeriod x (2 * Real.pi) := by
      refine ⟨Real.two_pi_pos, fun t => ?_, fun Q hQ h => ?_⟩
      · simp only [x]; push_cast; rw [add_mul, Complex.exp_add, exp_two_pi_mul_I, mul_one]
      · have := h 0
        simp only [x, zero_add, ofReal_zero, zero_mul, exp_zero] at this
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 this
        have e : Q = n * (2 * Real.pi) := by
          have := mul_right_cancel₀ I_ne_zero (hn.trans (by ring : _ = (n * (2 * Real.pi) : ℂ) * I))
          exact_mod_cast this
        have hn0 : (0:ℝ) < n := by
          rw [e] at hQ; exact pos_of_mul_pos_left hQ Real.two_pi_pos.le
        have : (1:ℝ) ≤ n := by exact_mod_cast (show 0 < n by exact_mod_cast hn0)
        rw [e]; nlinarith [Real.two_pi_pos]
    refine ⟨x, 2 * Real.pi, hx, ⟨0, Real.pi, fun e => ?_⟩, period, ?_, ?_, ?_⟩
    · have := congrArg Complex.re e
      rw [re_, re_, Real.cos_zero, Real.cos_pi] at this; norm_num at this
    · ext w
      rw [mem_sphere_zero_iff_norm]
      constructor
      · rintro ⟨t, rfl⟩; exact norm_exp_ofReal_mul_I t
      · intro hw
        refine ⟨arg w, ?_⟩
        have := norm_mul_exp_arg_mul_I w
        rwa [hw, ofReal_one, one_mul] at this
    · rintro ⟨t, ht⟩; exact exp_ne_zero _ ht
    · have e : winding x (2 * Real.pi) 0 = 1 := by
        rw [winding, intervalIntegral.integral_congr (g := fun _ => I), intervalIntegral.integral_const]
        · rw [sub_zero, real_smul]
          push_cast
          exact div_self two_pi_I_ne_zero
        · intro t _
          simp only [(dx t).deriv, sub_zero]
          exact mul_div_cancel_right₀ _ (exp_ne_zero _)
      rw [e]; exact one_ne_zero

end Arche.Lessons.PlaneFlows.Bendixson

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Arche.Lessons.ConservationLaws.Boundary

/-!
# The jump condition

The certificate of `ana.conservation.jump.proof`. Away from the curve the weak form is the equation. At the
curve integration by parts leaves `f(u) - s'u`, which must be the same on both sides.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Arche.Lessons.ConservationLaws.Jump
noncomputable section

variable {W V : Set (ℝ × ℝ)} {U F u φ : ℝ × ℝ → ℝ} {I : Set ℝ} {s um up f : ℝ → ℝ}

/-! ### Step 1 -/

/-- The product of a function that is `C¹` on `W` with a test function of `W` is `C¹` on the plane, and the
integrals of its partial derivatives are `0`. -/
lemma no_boundary (hW : IsOpen W) (hU : ContDiffOn ℝ 1 U W) (hφ : Test W φ) (v : ℝ × ℝ) :
    Integrable (fun p => fderiv ℝ (fun p => U p * φ p) p v) ∧
    ∫ p, fderiv ℝ (fun p => U p * φ p) p v = 0 := by
  have c1 : ContDiff ℝ 1 fun p => U p * φ p := by
    refine contDiff_iff_contDiffAt.mpr fun p => ?_
    by_cases hp : p ∈ tsupport φ
    · exact (hU.contDiffAt (hW.mem_nhds (hφ.sub hp))).mul (hφ.smooth.of_le (by simp)).contDiffAt
    · refine contDiffAt_const (c := (0:ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hp] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have cs : HasCompactSupport fun p => U p * φ p := hφ.compact.mul_left
  have i1 : Integrable (fun p => fderiv ℝ (fun p => U p * φ p) p v) :=
    ((c1.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (cs.fderiv_apply ℝ v)
  refine ⟨i1, ?_⟩
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := (volume : Measure (ℝ × ℝ)))
    (f := fun _ => (1:ℝ)) (g := fun p => U p * φ p) (v := v) (by simp) (by simpa using i1)
    (by simpa using c1.continuous.integrable_of_hasCompactSupport cs) (fun x _ => differentiableAt_const _)
    (fun x _ => c1.differentiable (by simp) x)
  simpa using this

/-- For `φ ∈ 𝓓(W)` integration by parts gives no boundary terms. -/
lemma by_parts (hW : IsOpen W) (hU : ContDiffOn ℝ 1 U W) (hF : ContDiffOn ℝ 1 F W) (hφ : Test W φ) :
    pair W U F φ = -∫ p in W, (dt U p + dx F p) * φ p := by
  obtain ⟨i1, e1⟩ := no_boundary hW hU hφ (0, 1)
  obtain ⟨i2, e2⟩ := no_boundary hW hF hφ (1, 0)
  have z : ∀ {h : ℝ × ℝ → ℝ} (v), ∀ p ∉ W, fderiv ℝ (fun p => h p * φ p) p v = 0 := by
    intro h v p hp
    have : (fun p => h p * φ p) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds fun h => hp (hφ.sub h)] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    rw [this.fderiv_eq]; simp
  have w1 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure (ℝ × ℝ)))
    (z (h := U) (0, 1))
  have w2 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := (volume : Measure (ℝ × ℝ)))
    (z (h := F) (1, 0))
  rw [e1] at w1
  rw [e2] at w2
  have dφ := hφ.smooth.differentiable (by simp)
  have d : ∀ {h : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 h W → ∀ p ∈ W, DifferentiableAt ℝ h p := fun hh p hp =>
    (hh.differentiableOn (by simp)).differentiableAt (hW.mem_nhds hp)
  have key : ∀ p ∈ W, U p * dt φ p + F p * dx φ p = (fderiv ℝ (fun p => U p * φ p) p (0, 1)
      + fderiv ℝ (fun p => F p * φ p) p (1, 0)) - (dt U p + dx F p) * φ p := by
    intro p hp
    have h1 := dt_mul (d hU p hp) (dφ p)
    have h2 := dx_mul (d hF p hp) (dφ p)
    simp only [dt, dx] at h1 h2 ⊢
    rw [h1, h2]; ring
  have ig : IntegrableOn (fun p => (dt U p + dx F p) * φ p) W := by
    have cg : Continuous fun p => (dt U p + dx F p) * φ p := continuousOn_univ.mp
      (glue hW (isClosed_tsupport φ) hφ.sub ((((continuousOn_dt hW hU).add
        (continuousOn_dx hW hF)).mul hφ.smooth.continuous.continuousOn).mono inter_subset_left)
        fun p hp => by rw [image_eq_zero_of_notMem_tsupport hp, mul_zero])
    exact (cg.integrable_of_hasCompactSupport hφ.compact.mul_left).integrableOn
  have i3 : IntegrableOn (fun p => fderiv ℝ (fun p => U p * φ p) p (0, 1)
      + fderiv ℝ (fun p => F p * φ p) p (1, 0)) W := (i1.add i2).integrableOn
  rw [pair, setIntegral_congr_fun hW.measurableSet key, integral_sub i3 ig, integral_add i1.integrableOn i2.integrableOn, w1, w2]
  ring

/-- If `∫ g φ ≥ 0` for all `φ ≥ 0`, then `g ≥ 0`: otherwise take `φ` with support where `g < 0`. -/
lemma nonneg_of_tests {g : ℝ × ℝ → ℝ} (hW : IsOpen W) (hg : ContinuousOn g W)
    (h : ∀ φ, Test W φ → (∀ p, 0 ≤ φ p) → 0 ≤ ∫ p in W, g p * φ p) : ∀ p ∈ W, 0 ≤ g p := by
  intro p hp
  by_contra! hneg
  have oN : IsOpen (W ∩ g ⁻¹' Iio 0) := hg.isOpen_inter_preimage hW isOpen_Iio
  obtain ⟨φ, hφ, h0, hpos⟩ := bump oN ⟨hp, hneg⟩
  have hφW := hφ.mono inter_subset_left
  have z : ∀ q ∉ W, -(g q * φ q) = 0 := fun q hq => by rw [hφW.zero hq]; ring
  have cg : Continuous fun q => -(g q * φ q) := continuousOn_univ.mp
    (glue hW (isClosed_tsupport φ) hφW.sub
      ((hg.mul hφ.smooth.continuous.continuousOn).neg.mono inter_subset_left)
      fun p hp => by rw [image_eq_zero_of_notMem_tsupport hp]; ring)
  have pos : 0 < ∫ q, -(g q * φ q) := by
    refine cg.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := p) (hφ.compact.mul_left.neg)
      (fun q => ?_) (neg_ne_zero.mpr (mul_ne_zero hneg.ne hpos.ne'))
    by_cases hq : q ∈ W ∩ g ⁻¹' Iio 0
    · have h2 : g q < 0 := hq.2
      have := mul_nonneg (neg_nonneg.mpr h2.le) (h0 q)
      simp only [Pi.zero_apply]; linarith
    · simp [hφ.zero hq]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero z, integral_neg] at pos
  linarith [h φ hφW h0]

/-- Step 1, for one of the two sides `W`. -/
theorem step1 (hW : IsOpen W) (hU : ContDiffOn ℝ 1 U W) (hF : ContDiffOn ℝ 1 F W) :
    (∀ φ, Test W φ → pair W U F φ = 0) ↔ ∀ p ∈ W, dt U p + dx F p = 0 := by
  constructor
  · intro h p hp
    have cg := (continuousOn_dt hW hU).add (continuousOn_dx hW hF)
    have e : ∀ φ, Test W φ → ∫ p in W, (dt U p + dx F p) * φ p = 0 := fun φ hφ => by
      have := h φ hφ
      rwa [by_parts hW hU hF hφ, neg_eq_zero] at this
    refine le_antisymm ?_ (nonneg_of_tests hW cg (fun φ hφ _ => (e φ hφ).ge) p hp)
    have := nonneg_of_tests (g := fun p => -(dt U p + dx F p)) hW cg.neg (fun φ hφ _ => by
      simp only [neg_mul, integral_neg]; rw [e φ hφ, neg_zero]) p hp
    linarith
  · intro h φ hφ
    rw [by_parts hW hU hF hφ, setIntegral_congr_fun (g := fun _ => 0) hW.measurableSet
      fun p hp => by simp [h p hp]]
    simp

/-! ### Step 3 -/

/-- ana.conservation.jump.proof. `I` is the interval `(α,β)`; any open set will do. The limits of `u` at the
curve from both sides are `u_-(t)` and `u_+(t)`. -/
theorem jump (hf : ContDiff ℝ 1 f) (hI : IsOpen I) (hs : ContDiffOn ℝ 1 s I) (hV : IsOpen V)
    (hVI : ∀ p ∈ V, p.2 ∈ I) (hcu : ∀ t ∈ I, (s t, t) ∈ V)
    (hu : ContDiffOn ℝ 1 u (leftOf s V)) (hu' : ContDiffOn ℝ 1 u (rightOf s V))
    (hm : ∀ t ∈ I, Tendsto u (𝓝[leftOf s V] (s t, t)) (𝓝 (um t)))
    (hp : ∀ t ∈ I, Tendsto u (𝓝[rightOf s V] (s t, t)) (𝓝 (up t))) :
    (∀ φ, Test V φ → pair V u (fun p => f (u p)) φ = 0) ↔
      (∀ p ∈ leftOf s V ∪ rightOf s V, dt u p + dx (fun p => f (u p)) p = 0) ∧
      ∀ t ∈ I, deriv s t * (up t - um t) = f (up t) - f (um t) := by
  have oL := isOpen_leftOf hs.continuousOn hV hVI
  have oR := isOpen_rightOf hs.continuousOn hV hVI
  have hF := hf.comp_contDiffOn hu
  have hF' := hf.comp_contDiffOn hu'
  have lim : ∀ {S : Set (ℝ × ℝ)} {c : ℝ → ℝ}, (∀ t ∈ I, Tendsto u (𝓝[S] (s t, t)) (𝓝 (c t))) →
      ∀ t, (s t, t) ∈ V → Tendsto u (𝓝[S] (s t, t)) (𝓝 (c t)) ∧
        Tendsto (fun p => f (u p)) (𝓝[S] (s t, t)) (𝓝 (f (c t))) := fun h t ht =>
    ⟨h t (hVI _ ht), (hf.continuous.tendsto _).comp (h t (hVI _ ht))⟩
  let b : ℝ → ℝ := fun t => (f (um t) - deriv s t * um t) - (f (up t) - deriv s t * up t)
  -- Step 2 for both sides
  have bd : (∀ p ∈ leftOf s V ∪ rightOf s V, dt u p + dx (fun p => f (u p)) p = 0) → ∀ φ, Test V φ →
      pair V u (fun p => f (u p)) φ = ∫ t in I, b t * φ (s t, t) := fun ha φ hφ =>
    (boundary hI hs hV hVI hu hF hu' hF' (fun p hp => ha p (.inl hp)) (fun p hp => ha p (.inr hp))
      (fun t ht => (lim hm t ht).1) (fun t ht => (lim hm t ht).2)
      (fun t ht => (lim hp t ht).1) (fun t ht => (lim hp t ht).2) hφ).2
  have hb : ∀ t, b t = 0 ↔ deriv s t * (up t - um t) = f (up t) - f (um t) := fun t => by
    simp only [b]; constructor <;> intro h <;> linarith
  constructor
  · intro h
    have ha : ∀ p ∈ leftOf s V ∪ rightOf s V, dt u p + dx (fun p => f (u p)) p = 0 := by
      rintro p (hp | hp)
      · exact (step1 oL hu hF).mp (fun φ hφ => by
          rw [← pair_restrict hV.measurableSet leftOf_subset hφ]
          exact h φ (hφ.mono leftOf_subset)) p hp
      · exact (step1 oR hu' hF').mp (fun φ hφ => by
          rw [← pair_restrict hV.measurableSet rightOf_subset hφ]
          exact h φ (hφ.mono rightOf_subset)) p hp
    refine ⟨ha, fun t ht => (hb t).mp ?_⟩
    have eI : {t | t ∈ I ∧ (s t, t) ∈ V} = I := by ext t; exact ⟨fun h => h.1, fun h => ⟨h, hcu t h⟩⟩
    have c1 := eI ▸ limit_continuousOn hI hs hV hu fun t ht => (lim hm t ht).1
    have c2 := eI ▸ limit_continuousOn' hI hs hV hu' fun t ht => (lim hp t ht).1
    have c3 : ContinuousOn (deriv s) I := hs.continuousOn_deriv_of_isOpen hI le_rfl
    have cb : ContinuousOn b I := ((hf.continuous.comp_continuousOn c1).sub (c3.mul c1)).sub
      ((hf.continuous.comp_continuousOn c2).sub (c3.mul c2))
    refine le_antisymm ?_ (nonneg_on_curve hI hs.continuousOn hV hcu cb
      (fun φ hφ _ => by rw [← bd ha φ hφ, h φ hφ]) t ht)
    have := nonneg_on_curve (c := fun t => -b t) hI hs.continuousOn hV hcu cb.neg
      (fun φ hφ _ => by simp only [neg_mul, integral_neg]; rw [← bd ha φ hφ, h φ hφ, neg_zero]) t ht
    linarith
  · rintro ⟨ha, h⟩ φ hφ
    rw [bd ha φ hφ, setIntegral_congr_fun (g := fun _ => 0) hI.measurableSet
      fun t ht => by simp [(hb t).mpr (h t ht)]]
    simp

/-- ana.conservation.jump, the flux `u²/2`: the speed of a jump is the mean of the two values. -/
theorem burgers_speed {a b σ : ℝ} (h : a ≠ b) : σ * (b - a) = b^2/2 - a^2/2 ↔ σ = (a + b)/2 := by
  have : b - a ≠ 0 := sub_ne_zero.mpr h.symm
  constructor
  · intro e; apply mul_right_cancel₀ this; linarith
  · rintro rfl; ring

end
end Arche.Lessons.ConservationLaws.Jump

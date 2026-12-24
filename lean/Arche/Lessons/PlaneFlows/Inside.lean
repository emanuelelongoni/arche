import Arche.Lessons.PlaneFlows.Flux

/-! Certificate of `ana.plane-flows.inside.proof`. The plane is `ℂ`, and `(F₁, F₂)` is
`F₁ + i F₂`. Steps 1 and 2 are in `Jump.lean`, Step 3 is in `Flux.lean`. -/

open Set Filter Topology Metric Complex MeasureTheory
namespace Arche.Lessons.PlaneFlows.Inside
open Shared Jump Flux

/-- The winding number of the curve `x` on `[0, P]` around `w`. -/
noncomputable def winding (x : ℝ → ℂ) (P : ℝ) (w : ℂ) : ℂ :=
  (∫ t in (0:ℝ)..P, deriv x t / (x t - w)) / (2 * Real.pi * I)

/-- The points outside the curve with a winding number that is not `0`. -/
def insideOf (x : ℝ → ℂ) (P : ℝ) : Set ℂ := {w | w ∉ range x ∧ winding x P w ≠ 0}

/-- `∂F₁/∂x₁ + ∂F₂/∂x₂`. -/
noncomputable def divergence (F : ℂ → ℂ) (z : ℂ) : ℝ := (fderiv ℝ F z 1).re + (fderiv ℝ F z I).im

/-- Every connected component of the set is unbounded. -/
def UnboundedComponents (S : Set ℂ) : Prop :=
  ∀ w ∈ S, ¬ Bornology.IsBounded (connectedComponentIn S w)

variable {f : ℂ → ℂ} {U : Set ℂ} {x : ℝ → ℂ} {P : ℝ}

/-- A closed orbit is a simple closed curve whose derivative is never zero. -/
lemma curve (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hx : IsSol f U x univ)
    (nc : ∃ s t, x s ≠ x t) (hP : IsPeriod x P) : Curve x (fun t => f (x t)) P := by
  obtain ⟨Q, hQ, -, h, -⟩ := hx.period hU hf ⟨P, hP.1, hP.2.1⟩ nc
  have e : Q = P := le_antisymm (hQ.2.2 P hP.1 hP.2.1) (hP.2.2 Q hQ.1 hQ.2.1)
  subst e
  obtain ⟨s, t, hst⟩ := nc
  refine ⟨hP.1, hP.2.1, ?_, fun t => hx.hasDerivAt univ_mem, h, fun u =>
    hx.ne_zero hU hf ordConnected_univ (mem_univ s) (mem_univ t) hst (mem_univ u)⟩
  exact continuousOn_univ.1 (hf.continuousOn.comp hx.continuousOn fun t ht => (hx t ht).1)

lemma winding_eq (h : ∀ t, HasDerivAt x (f (x t)) t) (w : ℂ) :
    winding x P w = wind x (fun t => f (x t)) P w := by
  unfold winding wind arcInt
  simp only [fun t => (h t).deriv]

/-- Step 4: the flux, for a simple closed curve. -/
theorem flux {v : ℝ → ℂ} (h : Curve x v P) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (he : wind x v P '' (range x)ᶜ = {0, (ε:ℂ)}) {O : Set ℂ} {F : ℂ → ℂ} (hO : IsOpen O)
    (sub : region x v P ε ∪ range x ⊆ O) (hF : ContDiffOn ℝ 1 F O) :
    IntegrableOn (divergence F) (region x v P ε) ∧
    ∫ t in (0:ℝ)..P, ((F (x t)).re * (v t).im - (F (x t)).im * (v t).re) =
      ε * ∫ w in region x v P ε, divergence F w := by
  obtain ⟨oD, -, -, cD⟩ := h.inside hε he
  set D := region x v P ε with hD
  -- change `F` far away from the inside
  obtain ⟨g, V, oV, KV, -, eg, cg, sg⟩ := cutoff hO hF cD sub
  let φ : ℂ → ℂ := fun z => starRingEnd ℂ (g z)
  have cφ : ContDiff ℝ 1 φ := conjCLE.contDiff.comp cg
  have sφ : HasCompactSupport φ := sg.comp_left (map_zero _)
  have dφ (z u : ℂ) : fderiv ℝ φ z u = starRingEnd ℂ (fderiv ℝ g z u) := by
    have := (conjCLE.toContinuousLinearMap.hasFDerivAt (x := g z)).comp z
      ((cg.differentiable one_ne_zero z).hasFDerivAt)
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L u) this.fderiv
  have re_dbar (z : ℂ) : (2 * dbar φ z).re = divergence g z := by
    rw [dbar, mul_div_cancel₀ _ two_ne_zero, dφ, dφ, divergence, add_re, conj_re, I_mul_re, conj_im,
      neg_neg]
  have cdiv : Continuous (divergence g) := by
    have := cont_dbar cφ
    rw [show divergence g = fun z => (2 * dbar φ z).re from funext fun z => (re_dbar z).symm]
    fun_prop
  have dFg : EqOn (divergence g) (divergence F) D := fun z hz => by
    have : g =ᶠ[𝓝 z] F := eg.eventuallyEq_of_mem (oV.mem_nhds (KV (.inl hz)))
    simp only [divergence, this.fderiv_eq]
  have intg : IntegrableOn (divergence g) D :=
    (cdiv.continuousOn.integrableOn_compact cD).mono_set subset_union_left
  refine ⟨intg.congr_fun dFg oD.measurableSet, ?_⟩
  have key := congrArg Complex.im (formula h cφ sφ)
  have cx := h.cx
  have cv := h.cont
  have cgg := cg.continuous
  have left : (∫ t in (0:ℝ)..P, φ (x t) * v t).im =
      ∫ t in (0:ℝ)..P, ((F (x t)).re * (v t).im - (F (x t)).im * (v t).re) := by
    have c : Continuous fun t => φ (x t) * v t := (cφ.continuous.comp cx).mul cv
    rw [← imCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (c.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [imCLM_apply, φ, mul_im, conj_re, conj_im, eg (KV (.inr (mem_range_self t)))]
    ring
  -- outside the curve `n` is `ε` on the inside and `0` elsewhere
  have ae : (fun z => dbar φ z * wind x v P z) =ᵐ[volume] D.indicator fun z => dbar φ z * ε := by
    have hn : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ range x := measure_eq_zero_iff_ae_notMem.1 (null h)
    filter_upwards [hn] with z hz
    by_cases hzD : z ∈ D
    · rw [indicator_of_mem hzD, hzD.2]
    · rw [indicator_of_notMem hzD]
      have : wind x v P z ∈ ({0, (ε:ℂ)} : Set ℂ) := he ▸ mem_image_of_mem _ hz
      rw [this.resolve_right fun e => hzD ⟨hz, e⟩, mul_zero]
  have right : (2 * I * ∫ z, dbar φ z * wind x v P z).im = ε * ∫ w in D, divergence F w := by
    rw [integral_congr_ae ae, integral_indicator oD.measurableSet, integral_mul_const,
      ← setIntegral_congr_fun oD.measurableSet dFg]
    have c : IntegrableOn (dbar φ) D :=
      ((cont_dbar cφ).continuousOn.integrableOn_compact cD).mono_set subset_union_left
    have e : ∫ w in D, divergence g w = 2 * (∫ w in D, dbar φ w).re := by
      rw [← reCLM_apply (∫ w in D, dbar φ w), ← ContinuousLinearMap.integral_comp_comm _ c,
        ← integral_const_mul]
      refine setIntegral_congr_fun oD.measurableSet fun z _ => ?_
      rw [← re_dbar]; simp
    rw [e, show 2 * I * ((∫ w in D, dbar φ w) * (ε:ℂ)) =
      ((2 * ε : ℝ) : ℂ) * (I * ∫ w in D, dbar φ w) by push_cast; ring, im_ofReal_mul, I_mul_im]
    ring
  rw [← left, key, right]

/-- Step 5. -/
lemma holes {v : ℝ → ℂ} (h : Curve x v P) (hr : range x ⊆ U) (hc : UnboundedComponents Uᶜ)
    {m : ℂ} (hb : Bornology.IsBounded (region x v P m)) : region x v P m ⊆ U := by
  intro w hw
  by_contra hn
  refine hc w hn (hb.subset fun z hz => ?_)
  have sub := connectedComponentIn_subset Uᶜ w
  have off : ∀ z ∈ connectedComponentIn Uᶜ w, z ∉ range x := fun z hz hr' => sub hz (hr hr')
  refine ⟨off z hz, ?_⟩
  rw [← hw.2]
  exact const_of_int isPreconnected_connectedComponentIn
    (fun z hz => (h.contAt (off z hz)).continuousWithinAt) (fun z hz => h.int (off z hz)) hz
    (mem_connectedComponentIn hn)

/-- A set that contains with each point a ray from this point has unbounded components. -/
lemma unbounded_of_ray {S : Set ℂ} (h : ∀ w ∈ S, ∃ d : ℂ, d ≠ 0 ∧ ∀ s : ℝ, 0 ≤ s → w + s * d ∈ S) :
    UnboundedComponents S := by
  intro w hw hb
  obtain ⟨d, hd, hs⟩ := h w hw
  have pre : IsPreconnected ((fun s : ℝ => w + s * d) '' Ici 0) :=
    isPreconnected_Ici.image _ (by fun_prop)
  have sub := pre.subset_connectedComponentIn (x := w) (F := S) ⟨0, by simp, by simp⟩
    (by rintro _ ⟨s, h0, rfl⟩; exact hs s h0)
  obtain ⟨R, hR⟩ := (hb.subset sub).exists_norm_le
  have hd' := norm_pos_iff.2 hd
  have R0 : 0 ≤ R := (norm_nonneg _).trans (hR w ⟨0, by simp, by simp⟩)
  let s := (R + ‖w‖ + 1) / ‖d‖
  have h0 : 0 ≤ s := by positivity
  have h1 := hR _ ⟨s, h0, rfl⟩
  have h2 : ‖(s:ℂ) * d‖ = R + ‖w‖ + 1 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg h0]; simp only [s]; field_simp
  have h3 := norm_sub_le (w + s * d) w
  rw [add_sub_cancel_left, h2] at h3
  simp only at h1
  linarith

/-- The plane, a disc and a quadrant have a complement with unbounded components. -/
lemma examples : UnboundedComponents (univ : Set ℂ)ᶜ ∧
    (∀ (c : ℂ) (r : ℝ), 0 < r → UnboundedComponents (ball c r)ᶜ) ∧
    UnboundedComponents {z : ℂ | 0 < z.re ∧ 0 < z.im}ᶜ := by
  refine ⟨fun w hw => absurd trivial hw, fun c r hr => unbounded_of_ray fun w hw => ?_,
    unbounded_of_ray fun w hw => ?_⟩
  · rw [mem_compl_iff, mem_ball_iff_norm, not_lt] at hw
    refine ⟨w - c, fun e => by rw [e, norm_zero] at hw; linarith, fun s hs => ?_⟩
    rw [mem_compl_iff, mem_ball_iff_norm, not_lt,
      show w + s * (w - c) - c = ((1 + s : ℝ) : ℂ) * (w - c) by push_cast; ring, norm_mul, norm_real,
      Real.norm_of_nonneg (by linarith)]
    nlinarith
  · by_cases h : 0 < w.re
    · have h' : w.im ≤ 0 := by by_contra! hn; exact hw ⟨h, hn⟩
      refine ⟨-I, by simp, fun s hs hm => ?_⟩
      have := hm.2
      simp at this; linarith
    · refine ⟨-1, by simp, fun s hs hm => h ?_⟩
      have := hm.1
      simp at this; linarith

/-- `ana.plane-flows.inside.proof`: parts (a), (b), (c), and the examples in (c). The set `D` is
`{w | w ∉ range x ∧ winding x P w = ε}`, which is also `insideOf x P`. -/
theorem inside (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    (∀ (x : ℝ → ℂ) (P : ℝ), IsSol f U x univ → (∃ s t, x s ≠ x t) → IsPeriod x P →
      ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ winding x P '' (range x)ᶜ = {0, (ε:ℂ)} ∧
        ∃ D : Set ℂ, D = {w | w ∉ range x ∧ winding x P w = ε} ∧ D = insideOf x P ∧
          IsOpen D ∧ Bornology.IsBounded D ∧ D.Nonempty ∧ IsCompact (D ∪ range x) ∧
          (∀ (O : Set ℂ) (F : ℂ → ℂ), IsOpen O → D ∪ range x ⊆ O → ContDiffOn ℝ 1 F O →
            IntegrableOn (divergence F) D ∧
            ∫ t in (0:ℝ)..P, ((F (x t)).re * (deriv x t).im - (F (x t)).im * (deriv x t).re) =
              ε * ∫ w in D, divergence F w) ∧
          (UnboundedComponents Uᶜ → D ⊆ U)) ∧
    (UnboundedComponents (univ : Set ℂ)ᶜ ∧
      (∀ (c : ℂ) (r : ℝ), 0 < r → UnboundedComponents (ball c r)ᶜ) ∧
      UnboundedComponents {z : ℂ | 0 < z.re ∧ 0 < z.im}ᶜ) := by
  refine ⟨fun x P hx nc hP => ?_, examples⟩
  have h := curve hU hf hx nc hP
  have d (t : ℝ) : HasDerivAt x (f (x t)) t := h.deriv t
  have we : winding x P = wind x (fun t => f (x t)) P := funext (winding_eq d)
  have dx (t : ℝ) : deriv x t = f (x t) := (d t).deriv
  obtain ⟨ε, hε, he⟩ := h.values
  obtain ⟨h1, h2, h3, h4⟩ := h.inside hε he
  have ne : (ε:ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> simp
  refine ⟨ε, hε, by rw [we]; exact he, region x (fun t => f (x t)) P ε, by rw [we]; rfl, ?_, h1, h2,
    h3, h4, fun O F hO sub hF => ?_, fun hc => holes h ?_ hc h2⟩
  · ext w
    simp only [insideOf, we, region, mem_ofPred_eq]
    refine and_congr_right fun hw => ⟨fun e => by rw [e]; exact ne, fun e => ?_⟩
    have : wind x (fun t => f (x t)) P w ∈ ({0, (ε:ℂ)} : Set ℂ) := he ▸ mem_image_of_mem _ hw
    exact this.resolve_left e
  · simp only [dx]
    exact flux h hε he hO sub hF
  · rintro _ ⟨t, rfl⟩; exact (hx t trivial).1

end Arche.Lessons.PlaneFlows.Inside

import Arche.Lessons.PlaneFlows.Shared
import Arche.Lessons.PlaneFlows.LimitSets
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Certificate of `ana.plane-flows.false-bounded.witness`. The plane is `ℂ`. -/

open Set Filter Topology Metric Complex
namespace Arche.Lessons.PlaneFlows.FalseBounded

/-- The speed of the angle. -/
noncomputable def ang (z : ℂ) : ℝ := 1 - z.re / ‖z‖ + (‖z‖ - 1)^2

/-- The field with `r' = -r (r-1)³` and `θ' = 1 - cos θ + (r-1)²`: the point `z = x + iy` moves
with the velocity `(r'/r) z + θ' i z`, which has the coordinates given in the text. -/
noncomputable def f (z : ℂ) : ℂ := ((-(‖z‖ - 1)^3 : ℝ) + (ang z : ℝ) * I) * z

/-- The plane without the origin. -/
def U : Set ℂ := {0}ᶜ

lemma coords (z : ℂ) : (f z).re = -(‖z‖ - 1)^3 * z.re - ang z * z.im ∧
    (f z).im = -(‖z‖ - 1)^3 * z.im + ang z * z.re := by
  constructor <;> simp only [f, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im] <;>
    ring

lemma smooth : ContDiffOn ℝ 1 f U := by
  intro z hz
  have hz0 : z ≠ 0 := hz
  have hn : ContDiffAt ℝ 1 (fun z : ℂ => ‖z‖) z := contDiffAt_norm ℝ hz0
  have hr : ContDiffAt ℝ 1 (fun z : ℂ => z.re) z := reCLM.contDiff.contDiffAt
  have h1 : ContDiffAt ℝ 1 (fun z : ℂ => -(‖z‖ - 1)^3) z :=
    ((hn.sub contDiffAt_const).pow 3).neg
  have h2 : ContDiffAt ℝ 1 ang z :=
    (contDiffAt_const.sub (hr.div hn (norm_ne_zero_iff.2 hz0))).add
      ((hn.sub contDiffAt_const).pow 2)
  exact (((ofRealCLM.contDiff.contDiffAt.comp z h1).add
    ((ofRealCLM.contDiff.contDiffAt.comp z h2).mul contDiffAt_const)).mul
      contDiffAt_id).contDiffWithinAt

/-- The equation for the distance `s = r - 1` from the circle: `s' = -(1+s)s³`. -/
lemma radius {x : ℝ → ℂ} {J : Set ℝ} (hx : IsSol f U x J) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun t => ‖x t‖ - 1) (-‖x t‖ * (‖x t‖ - 1)^3) J t := by
  have nz : 0 < ‖x t‖ := norm_pos_iff.2 (hx t ht).1
  have a := reCLM.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht).2
  have b := imCLM.hasFDerivAt.comp_hasDerivWithinAt t (hx t ht).2
  have c : HasDerivWithinAt (fun t => normSq (x t)) (2 * ‖x t‖^2 * (-(‖x t‖ - 1)^3)) J t := by
    refine ((a.mul a).add (b.mul b)).congr_deriv ?_
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [reCLM_apply, imCLM_apply, Function.comp_apply, (coords (x t)).1, (coords (x t)).2]
    ring
  have e (z : ℂ) : ‖z‖ = Real.sqrt (normSq z) := by
    rw [normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg z)]
  have d := (c.sqrt (normSq_pos.2 (hx t ht).1).ne').sub_const 1
  simp only [← e] at d
  refine d.congr_deriv ?_
  field_simp

/-- `s` stays positive and does not grow. -/
lemma stay {x : ℝ → ℂ} {T : ℝ} (hx : IsSol f U x (Icc 0 T)) (h0 : 1 < ‖x 0‖) :
    ∀ t ∈ Icc 0 T, 1 < ‖x t‖ ∧ ‖x t‖ ≤ ‖x 0‖ := by
  have up : ∀ t ∈ Icc 0 T, ‖x t‖ - 1 ≤ ‖x 0‖ - 1 := by
    refine Shared.barrier (fun t ht => radius hx ht) le_rfl fun t _ e => ?_
    have e' : ‖x t‖ = ‖x 0‖ := by linarith
    rw [e']
    have := pow_pos (sub_pos.2 h0) 3
    nlinarith
  let s₀ := ‖x 0‖ - 1
  have hs₀ : 0 < s₀ := sub_pos.2 h0
  let C := (1 + s₀) * s₀^2 + 1
  have low : ∀ t ∈ Icc 0 T, s₀ * Real.exp (-C * t) ≤ ‖x t‖ - 1 := by
    have hb (t : ℝ) : HasDerivAt (fun t => s₀ * Real.exp (-C * t)) (-C * (s₀ * Real.exp (-C*t))) t := by
      have h : HasDerivAt (fun t : ℝ => -C * t) (-C) t := by
        simpa using (hasDerivAt_id t).const_mul (-C)
      exact (h.exp.const_mul s₀).congr_deriv (by ring)
    refine image_le_of_deriv_right_lt_deriv_boundary'
      (f' := fun t => -C * (s₀ * Real.exp (-C*t))) (B' := fun t => -‖x t‖ * (‖x t‖ - 1)^3)
      (fun t _ => (hb t).continuousAt.continuousWithinAt) (fun t _ => (hb t).hasDerivWithinAt)
      (by simp [s₀]) (fun t ht => (radius hx ht).continuousWithinAt)
      (fun t ht => (radius hx (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht)) fun t ht e => ?_
    rw [e]
    have p : 0 < ‖x t‖ - 1 := by rw [← e]; positivity
    have u := up t (Ico_subset_Icc_self ht)
    set s := ‖x t‖ - 1
    have e1 : ‖x t‖ = 1 + s := by simp only [s]; ring
    rw [e1]
    have h1 : s ≤ s₀ := u
    have h2 : (1 + s) * s^2 ≤ (1 + s₀) * s₀^2 := by gcongr
    simp only [C]
    nlinarith
  intro t ht
  refine ⟨?_, by linarith [up t ht]⟩
  have := low t ht
  have : 0 < s₀ * Real.exp (-C * t) := by positivity
  linarith [low t ht]

/-- The ring `1 ≤ r ≤ R`. -/
def ring_ (R : ℝ) : Set ℂ := {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ R}

lemma ring_compact (R : ℝ) : IsCompact (ring_ R) :=
  (isCompact_closedBall (0:ℂ) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun z hz => by simpa using hz.2

lemma ring_sub (R : ℝ) : ring_ R ⊆ U := fun z hz h => by
  rw [mem_singleton_iff.1 h] at hz
  have := hz.1
  simp at this
  linarith

lemma mono_of {g g' : ℝ → ℝ} (hg : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt g (g' t) (Ici 0) t)
    (h : ∀ t, 0 ≤ t → 0 ≤ g' t) : MonotoneOn g (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht => (hg t ht).continuousWithinAt) (f' := g') (fun t ht => ?_) fun t ht => ?_
  · exact (hg t (interior_subset ht)).mono interior_subset
  · exact h t (interior_subset ht)

/-- A continuous function on `[0, ∞)` has a primitive. -/
lemma primitive {c : ℝ → ℝ} (hc : ContinuousOn c (Ici 0)) : ∃ C : ℝ → ℝ, C 0 = 0 ∧
    ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt C (c t) (Ici 0) t := by
  have h : Continuous fun t => c (max t 0) :=
    hc.comp_continuous (by fun_prop) fun t => mem_Ici.2 (le_max_right t 0)
  refine ⟨fun t => ∫ s in (0:ℝ)..t, c (max s 0), intervalIntegral.integral_same, fun t ht => ?_⟩
  have := (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 t)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt).hasDerivWithinAt (s := Ici 0)
  rwa [max_eq_left (mem_Ici.1 ht)] at this

/-- The solution is `e^{A + iB} x(0)`, where `A` and `B` are primitives of the two speeds. -/
lemma expform {x : ℝ → ℂ} (hx : IsSol f U x (Ici 0)) {A B : ℝ → ℝ} (A0 : A 0 = 0) (B0 : B 0 = 0)
    (dA : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt A (-(‖x t‖ - 1)^3) (Ici 0) t)
    (dB : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt B (ang (x t)) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    x t = exp ((A t : ℝ) + (B t : ℝ) * I) * x 0 := by
  have dF : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt
      (fun t : ℝ => exp (-((A t : ℝ) + (B t : ℝ) * I)) * x t) 0 (Ici 0) t := fun t ht => by
    have a : HasDerivWithinAt (fun t => ((A t : ℝ) : ℂ)) ((-(‖x t‖ - 1)^3 : ℝ) : ℂ) (Ici 0) t :=
      ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (dA t ht)
    have b : HasDerivWithinAt (fun t => ((B t : ℝ) : ℂ)) ((ang (x t) : ℝ) : ℂ) (Ici 0) t :=
      ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt t (dB t ht)
    refine ((a.add (b.mul_const I)).neg.cexp.mul (hx t ht).2).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.add_apply]
    rw [f]; ring
  have sub : Icc 0 t ⊆ Ici (0:ℝ) := Icc_subset_Ici_self
  have h := constant_of_derivWithin_zero
    (fun u hu => ((dF u (sub hu)).mono sub).differentiableWithinAt)
    (fun u hu => ((dF u hu.1).mono sub).derivWithin
      (uniqueDiffOn_Icc (hu.1.trans_lt hu.2) u (Ico_subset_Icc_self hu))) t ⟨ht, le_rfl⟩
  simp only [A0, B0, ofReal_zero, zero_mul, add_zero, neg_zero, exp_zero, one_mul] at h
  rw [← h, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, exp_zero, one_mul]

/-- Polar coordinates along a solution: the angle is `arg (x 0) + B`. -/
lemma polar {x : ℝ → ℂ} (hx : IsSol f U x (Ici 0)) : ∃ B : ℝ → ℝ, B 0 = 0 ∧
    (∀ t ∈ Ici (0:ℝ), HasDerivWithinAt B (ang (x t)) (Ici 0) t) ∧
    ∀ t, 0 ≤ t → x t = ‖x t‖ * exp ((B t + arg (x 0) : ℝ) * I) := by
  have cx := hx.continuousOn
  have cn : ContinuousOn (fun t => ‖x t‖) (Ici 0) := cx.norm
  have c1 : ContinuousOn (fun t => -(‖x t‖ - 1)^3) (Ici 0) :=
    ((cn.sub continuousOn_const).pow 3).neg
  have c2 : ContinuousOn (fun t => ang (x t)) (Ici 0) := by
    have : ContinuousOn (fun t => (x t).re / ‖x t‖) (Ici 0) :=
      (continuous_re.comp_continuousOn cx).div cn fun t ht => norm_ne_zero_iff.2 (hx t ht).1
    exact (continuousOn_const.sub this).add ((cn.sub continuousOn_const).pow 2)
  obtain ⟨A, A0, dA⟩ := primitive c1
  obtain ⟨B, B0, dB⟩ := primitive c2
  refine ⟨B, B0, dB, fun t ht => ?_⟩
  have h2 := expform hx A0 B0 dA dB ht
  have h1 : x t = (Real.exp (A t) * ‖x 0‖ : ℝ) * exp ((B t + arg (x 0) : ℝ) * I) := by
    rw [h2]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I (x 0)]
    push_cast
    rw [Complex.exp_add, add_mul, Complex.exp_add]; ring
  have h3 : ‖x t‖ = Real.exp (A t) * ‖x 0‖ := by
    rw [h1, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
  rw [h3]; exact h1

set_option maxHeartbeats 800000 in
/-- Every solution that starts outside the circle has the whole circle as its limit set. -/
lemma limit {x : ℝ → ℂ} (hx : IsSol f U x (Ici 0)) (h0 : 1 < ‖x 0‖)
    (hb : ∀ t, 0 ≤ t → 1 < ‖x t‖ ∧ ‖x t‖ ≤ ‖x 0‖) : omega x = sphere 0 1 := by
  let s := fun t => ‖x t‖ - 1
  have sp (t) (ht : 0 ≤ t) : 0 < s t := sub_pos.2 (hb t ht).1
  have ds : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt s (-‖x t‖ * s t^3) (Ici 0) t :=
    fun t ht => radius hx ht
  have anti {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : s b ≤ s a := by
    have := mono_of (fun t ht => (ds t ht).neg) (fun t ht => by
      have := mul_pos ((zero_lt_one).trans (hb t ht).1) (pow_pos (sp t ht) 3)
      linarith) (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab
    simpa using this
  -- the distance from the circle tends to `0`
  have small {ε : ℝ} (hε : 0 < ε) : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → s t < ε := by
    by_contra! hc
    have ge (t) (ht : 0 ≤ t) : ε ≤ s t := by
      obtain ⟨u, h1, h2⟩ := hc t ht
      exact h2.trans (anti ht h1)
    have hl (t : ℝ) : HasDerivWithinAt (fun t => ε^3 * t) (ε^3) (Ici 0) t := by
      simpa using ((hasDerivAt_id t).const_mul (ε^3)).hasDerivWithinAt
    have mon := mono_of (fun t ht => ((ds t ht).add (hl t)).neg) (fun t ht => by
      have h1 := pow_le_pow_left₀ hε.le (ge t ht) 3
      have h2 := mul_le_mul (hb t ht).1.le h1 (by positivity) (by positivity)
      linarith)
    let T := (s 0 + 1) / ε^3
    have hT : 0 ≤ T := by have := sp 0 le_rfl; positivity
    have := mon (mem_Ici.2 le_rfl) (mem_Ici.2 hT) hT
    have e : ε^3 * T = s 0 + 1 := by simp only [T]; field_simp
    simp only [Pi.neg_apply, Pi.add_apply, mul_zero] at this
    linarith [sp T hT]
  have cx := hx.continuousOn
  have cs : ContinuousOn s (Ici 0) := fun t ht => (ds t ht).continuousWithinAt
  -- the integral of `s²` tends to infinity
  obtain ⟨S, S0, dS⟩ := primitive (c := fun t => s t^2) (cs.pow 2)
  have big (B : ℝ) : ∃ T, 0 ≤ T ∧ B ≤ S T := by
    have dE : ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt (fun t => Real.log (s t) + ‖x 0‖ * S t)
        (-‖x t‖ * s t^3 / s t + ‖x 0‖ * s t^2) (Ici 0) t := fun t ht =>
      ((ds t ht).log (sp t ht).ne').add ((dS t ht).const_mul _)
    have mon := mono_of dE fun t ht => by
      have p := sp t ht
      rw [show -‖x t‖ * s t^3 / s t = -‖x t‖ * s t^2 by field_simp]
      nlinarith [(hb t ht).2, sq_nonneg (s t)]
    have hp : 0 < ‖x 0‖ := by linarith
    obtain ⟨T, hT, h⟩ := small (Real.exp_pos (Real.log (s 0) - ‖x 0‖ * B))
    refine ⟨T, hT, ?_⟩
    have h1 := mon (mem_Ici.2 le_rfl) (mem_Ici.2 hT) hT
    simp only [S0, mul_zero, add_zero] at h1
    have h2 := (Real.log_lt_iff_lt_exp (sp T hT)).2 (h T le_rfl)
    have : ‖x 0‖ * B ≤ ‖x 0‖ * S T := by linarith
    exact le_of_mul_le_mul_left this hp
  obtain ⟨B, B0, dB, pol⟩ := polar hx
  -- the angle grows at least as fast as the integral of `s²`
  have BS (t) (ht : 0 ≤ t) : S t ≤ B t := by
    have := mono_of (g := fun t => B t - S t) (g' := fun t => ang (x t) - s t ^ 2)
      (fun t ht => (dB t ht).sub (dS t ht)) (fun t ht => by
      have : (x t).re / ‖x t‖ ≤ 1 := div_le_one_of_le₀ (re_le_norm _) (norm_nonneg _)
      simp only [ang, s]
      linarith) (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    simp only [S0, B0, sub_zero] at this
    linarith
  ext z
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨τ, hτ, l⟩
    refine tendsto_nhds_unique l.norm (Metric.tendsto_nhds.2 fun ε hε => ?_)
    obtain ⟨T, hT, h⟩ := small hε
    filter_upwards [hτ.eventually_ge_atTop T] with k hk
    rw [Real.dist_eq, abs_of_pos (sp _ (hT.trans hk))]
    exact h _ hk
  · intro hz
    rw [LimitSets.mem_omega]
    intro ε hε T
    obtain ⟨T₁, h1, h2⟩ := small hε
    let T' := max T T₁
    have hT' : 0 ≤ T' := h1.trans (le_max_right _ _)
    -- a time at which the angle is that of `z`
    obtain ⟨n, hn⟩ := exists_nat_ge ((B T' + arg (x 0) - arg z) / (2 * Real.pi))
    let v := arg z - arg (x 0) + n * (2 * Real.pi)
    have hv : B T' ≤ v := by
      rw [div_le_iff₀ Real.two_pi_pos] at hn
      simp only [v]; linarith
    obtain ⟨T₂, h3, h4⟩ := big v
    obtain ⟨t, ht, e⟩ : ∃ t, T' ≤ t ∧ B t = v := by
      have hB : MonotoneOn S (Ici 0) := mono_of dS fun t _ => sq_nonneg _
      have h5 : v ≤ B (max T' T₂) := (h4.trans (hB (mem_Ici.2 h3)
        (mem_Ici.2 (h3.trans (le_max_right _ _))) (le_max_right _ _))).trans
          (BS _ (h3.trans (le_max_right _ _)))
      obtain ⟨t, ht, e⟩ := intermediate_value_Icc (le_max_left T' T₂)
        (fun t ht => ((dB t (mem_Ici.2 (hT'.trans ht.1))).continuousWithinAt.mono
          fun u hu => mem_Ici.2 (hT'.trans hu.1)) : ContinuousOn B (Icc T' (max T' T₂))) ⟨hv, h5⟩
      exact ⟨t, ht.1, e⟩
    have t0 := hT'.trans ht
    refine ⟨t, (le_max_left _ _).trans ht, ?_⟩
    have ez : z = exp ((arg z : ℝ) * I) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I z, hz, ofReal_one, one_mul]
    have ex : x t = ‖x t‖ * z := by
      conv_lhs => rw [pol t t0]
      conv_rhs => rw [ez]
      rw [e]
      congr 1
      simp only [v]
      push_cast
      rw [show ((arg z : ℂ) - arg (x 0) + n * (2 * Real.pi) + arg (x 0)) * I =
        arg z * I + n * (2 * Real.pi * I) by ring, Complex.exp_add, exp_nat_mul_two_pi_mul_I, mul_one]
    rw [dist_eq_norm, ex]
    rw [show (‖x t‖ : ℂ) * z - z = ((‖x t‖ - 1 : ℝ) : ℂ) * z by push_cast; ring, norm_mul, hz,
      mul_one, norm_real, Real.norm_of_nonneg (sp t t0).le]
    exact h2 t ((le_max_right _ _).trans ht)

/-- The orbit that leaves the equilibrium and returns to it, `(t - i)/(t + i)`. -/
lemma circle_orbit : ∃ z : ℝ → ℂ, IsSol f U z univ ∧ range z = sphere 0 1 \ {1} ∧
    Tendsto z atTop (𝓝 1) ∧ Tendsto z atBot (𝓝 1) := by
  let z := fun t : ℝ => ((t:ℂ) - I) / (t + I)
  have n1 (t : ℝ) : (t:ℂ) + I ≠ 0 := fun e => by simpa using congrArg im e
  have n2 (t : ℝ) : (t:ℂ)^2 + 1 ≠ 0 := by
    have : (0:ℝ) < t^2 + 1 := by positivity
    exact_mod_cast this.ne'
  have form (t : ℝ) : z t = ⟨(t^2 - 1) / (t^2 + 1), -2 * t / (t^2 + 1)⟩ := by
    rw [mk_eq_add_mul_I]
    simp only [z]
    have := n1 t
    have := n2 t
    push_cast
    field_simp
    linear_combination (2 * (t:ℂ)) * I_sq
  have nz (t) : ‖z t‖ = 1 := by
    simp only [z]
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (n1 t))]
    rw [← Complex.norm_conj ((t:ℂ) + I)]
    simp [sub_eq_add_neg]
  have dz (t : ℝ) : HasDerivAt z (f (z t)) t := by
    have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    refine ((h.sub_const I).div (h.add_const I) (n1 t)).congr_deriv ?_
    have a : (ang (z t) : ℂ) = 2 / ((t:ℂ)^2 + 1) := by
      have p : (0:ℝ) < t^2 + 1 := by positivity
      have : ang (z t) = 2 / (t^2 + 1) := by
        rw [ang, nz, form]; field_simp; ring
      rw [this]; push_cast; ring
    rw [f, nz, a]
    simp only [z]
    have := n1 t
    have := n2 t
    push_cast
    field_simp
    linear_combination (2 * I) * I_sq
  have to1 {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => 2 / |t|) l (𝓝 0)) (h0 : ∀ᶠ t in l, t ≠ 0) :
      Tendsto z l (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hl
    filter_upwards [h0] with t ht
    have e : z t - 1 = -2 * I / (t + I) := by
      simp only [z]; have := n1 t; field_simp; ring
    have h1 : |t| ≤ ‖(t:ℂ) + I‖ := by simpa using abs_re_le_norm ((t:ℂ) + I)
    have h2 : 0 < |t| := abs_pos.2 ht
    rw [e, norm_div]
    simp only [norm_mul, norm_neg, norm_I, mul_one, Complex.norm_ofNat]
    gcongr
  refine ⟨z, isSol_univ.2 fun t => ⟨?_, dz t⟩, ?_, ?_, ?_⟩
  · intro h
    have := nz t
    rw [mem_singleton_iff.1 h, norm_zero] at this
    norm_num at this
  · ext w
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨by rw [mem_sphere_zero_iff_norm]; exact nz t, fun h => ?_⟩
      have h1 := congrArg re (mem_singleton_iff.1 h)
      have p : (0:ℝ) < t^2 + 1 := by positivity
      rw [form, one_re] at h1
      simp only at h1
      rw [div_eq_one_iff_eq p.ne'] at h1
      linarith
    · rintro ⟨h1, h2⟩
      have h3 : w.re^2 + w.im^2 = 1 := by
        rw [mem_sphere_zero_iff_norm] at h1
        have := normSq_eq_norm_sq w
        rw [h1, normSq_apply] at this
        linarith
      have h4 : 1 - w.re ≠ 0 := fun e => by
        have r : w.re = 1 := by linarith
        have i : w.im = 0 := by
          rw [r] at h3
          exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
        exact h2 (Complex.ext (by simpa using r) (by simpa using i))
      refine ⟨-w.im / (1 - w.re), ?_⟩
      have e : (-w.im / (1 - w.re))^2 + 1 = 2 / (1 - w.re) := by
        field_simp; linarith
      rw [form]
      apply Complex.ext
      · simp only
        rw [show (-w.im / (1 - w.re))^2 - 1 = 2 / (1 - w.re) - 2 by rw [← e]; ring, e]
        field_simp; ring
      · simp only
        rw [e]
        field_simp
  · refine to1 ?_ (eventually_ne_atTop 0)
    exact (tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_abs_atTop_atTop
  · refine to1 ?_ (eventually_ne_atBot 0)
    exact (tendsto_const_nhds (x := (2:ℝ))).div_atTop tendsto_abs_atBot_atTop

/-- `ana.plane-flows.false-bounded.witness`: the refuted claim is false, the limit set of every
solution that starts outside the unit circle is this circle, and the circle consists of the
equilibrium `1` and one orbit that tends to it in both directions of time. -/
theorem falseBounded :
    (IsOpen U ∧ ContDiffOn ℝ 1 f U ∧
      (∀ y : ℂ, 1 < ‖y‖ → ∃ x, IsSol f U x (Ici 0) ∧ x 0 = y ∧
        (∀ t, 0 ≤ t → 1 ≤ ‖x t‖ ∧ ‖x t‖ ≤ ‖y‖) ∧ omega x = sphere 0 1) ∧
      Equilibrium f U 1 ∧ (¬ ∃ p, sphere (0:ℂ) 1 = {p}) ∧ ¬ ClosedOrbit f U (sphere 0 1) ∧
      ∃ z : ℝ → ℂ, IsSol f U z univ ∧ range z = sphere 0 1 \ {1} ∧
        Tendsto z atTop (𝓝 1) ∧ Tendsto z atBot (𝓝 1)) ∧
    ¬ ∀ (U : Set ℂ) (f : ℂ → ℂ) (x : ℝ → ℂ) (K : Set ℂ), IsOpen U → ContDiffOn ℝ 1 f U →
      IsSol f U x (Ici 0) → IsCompact K → K ⊆ U → (∀ t, 0 ≤ t → x t ∈ K) →
      (∃ p, Equilibrium f U p ∧ omega x = {p}) ∨ ClosedOrbit f U (omega x) := by
  have oU : IsOpen U := isOpen_compl_singleton
  have sols : ∀ y : ℂ, 1 < ‖y‖ → ∃ x, IsSol f U x (Ici 0) ∧ x 0 = y ∧
      (∀ t, 0 ≤ t → 1 ≤ ‖x t‖ ∧ ‖x t‖ ≤ ‖y‖) ∧ omega x = sphere 0 1 := by
    intro y hy
    obtain ⟨x, hx, rfl, hK⟩ := exists_forward oU smooth (ring_compact ‖y‖) (ring_sub _)
      ⟨hy.le, le_rfl⟩ fun T _ x hx h0 t ht => by
        have := stay hx (by rw [h0]; exact hy) t ht
        rw [h0] at this
        exact ⟨this.1.le, this.2⟩
    exact ⟨x, hx, rfl, hK, limit hx hy fun t ht =>
      stay (hx.mono Icc_subset_Ici_self) hy t ⟨ht, le_rfl⟩⟩
  have eq1 : Equilibrium f U 1 := ⟨by simp [U], by simp [f, ang]⟩
  have ns : ¬ ∃ p, sphere (0:ℂ) 1 = {p} := by
    rintro ⟨p, hp⟩
    have h1 : (1:ℂ) ∈ sphere (0:ℂ) 1 := by simp
    have h2 : (-1:ℂ) ∈ sphere (0:ℂ) 1 := by simp
    rw [hp, mem_singleton_iff] at h1 h2
    have := h1.trans h2.symm
    norm_num at this
  have nc : ¬ ClosedOrbit f U (sphere 0 1) := by
    rintro ⟨x, hx, -, ⟨s, t, hne⟩, e⟩
    have h1 : (1:ℂ) ∈ sphere (0:ℂ) 1 := by simp
    rw [e] at h1
    obtain ⟨u, hu⟩ := h1
    exact hx.ne_zero oU smooth ordConnected_univ (mem_univ s) (mem_univ t) hne (mem_univ u)
      (by rw [hu]; exact eq1.2)
  refine ⟨⟨oU, smooth, sols, eq1, ns, nc, circle_orbit⟩, fun H => ?_⟩
  obtain ⟨x, hx, -, hK, hω⟩ := sols 2 (by simp)
  rcases H U f x _ oU smooth hx (ring_compact ‖(2:ℂ)‖) (ring_sub _) hK with ⟨p, -, h⟩ | h
  · exact ns ⟨p, hω.symm.trans h⟩
  · rw [hω] at h; exact nc h

end Arche.Lessons.PlaneFlows.FalseBounded

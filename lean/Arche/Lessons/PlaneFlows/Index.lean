import Arche.Lessons.PlaneFlows.Inside
import Arche.Lessons.Curves.RotationIndex
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Certificate of `ana.plane-flows.index.proof`. The plane is `ℂ`. -/

open Set Filter Topology Metric Complex MeasureTheory
namespace Arche.Lessons.PlaneFlows.Index
open Shared Jump Inside

/-- `θ` is a continuous angle of `u` on `[0, P]`. -/
def IsAngle (u : ℝ → ℂ) (P : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Icc 0 P) ∧ ∀ t ∈ Icc 0 P, u t = ‖u t‖ * exp (θ t * I)

/-- Step 1: with the arc length as parameter the rotation index applies. -/
lemma turns {x v : ℝ → ℂ} {P : ℝ} (h : Curve x v P) {θ : ℝ → ℝ} (hθ : IsAngle v P θ) :
    θ P - θ 0 = 2 * Real.pi ∨ θ P - θ 0 = -(2 * Real.pi) := by
  have hP := h.pos
  have cv := h.cont
  have npos (t) : 0 < ‖v t‖ := norm_pos_iff.2 (h.ne t)
  -- the arc length
  let Λ := fun t => ∫ s in (0:ℝ)..t, ‖v s‖
  have dΛ (t) : HasDerivAt Λ ‖v t‖ t :=
    intervalIntegral.integral_hasDerivAt_right (cv.norm.intervalIntegrable _ _)
      (cv.norm.stronglyMeasurableAtFilter _ _) cv.norm.continuousAt
  have Λ0 : Λ 0 = 0 := intervalIntegral.integral_same
  have mono : StrictMono Λ := strictMono_of_deriv_pos fun t => by rw [(dΛ t).deriv]; exact npos t
  have cΛ : Continuous Λ := continuous_iff_continuousAt.2 fun t => (dΛ t).continuousAt
  -- the speed is bounded below, so the arc length takes every value
  obtain ⟨m, hm, low⟩ : ∃ m > 0, ∀ t, m ≤ ‖v t‖ := by
    obtain ⟨t₀, -, ht₀⟩ := (isCompact_Icc (a := (0:ℝ)) (b := P)).exists_isMinOn
      (nonempty_Icc.2 hP.le) cv.norm.continuousOn
    refine ⟨‖v t₀‖, npos t₀, fun t => ?_⟩
    obtain ⟨u, hu, e⟩ := Function.Periodic.exists_mem_Ico₀ (f := v) h.vper hP t
    rw [e]; exact ht₀ (Ico_subset_Icc_self hu)
  have grow {s t : ℝ} (hst : s ≤ t) : m * (t - s) ≤ Λ t - Λ s :=
    Convex.mul_sub_le_image_sub_of_le_deriv convex_univ cΛ.continuousOn
      (fun t _ => (dΛ t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(dΛ t).deriv]; exact low t) s trivial t trivial hst
  have surj : Function.Surjective Λ := by
    refine cΛ.surjective ?_ ?_
    · refine tendsto_atTop_mono' _ (f₁ := fun t => m * t) ?_ (tendsto_id.const_mul_atTop hm)
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := grow ht; rw [Λ0] at this; linarith
    · have hle : ∀ᶠ t in atBot, Λ t ≤ m * t := by
        filter_upwards [eventually_le_atBot 0] with t ht
        have := grow ht; rw [Λ0] at this; linarith
      exact tendsto_atBot_mono' _ hle (tendsto_id.const_mul_atBot hm)
  let e := mono.orderIsoOfSurjective Λ surj
  let τ : ℝ → ℝ := e.symm
  have cτ : Continuous τ := e.symm.continuous
  have Λτ (s) : Λ (τ s) = s := e.apply_symm_apply s
  have τΛ (t) : τ (Λ t) = t := e.symm_apply_apply t
  have dτ (s) : HasDerivAt τ ‖v (τ s)‖⁻¹ s :=
    HasDerivAt.of_local_left_inverse cτ.continuousAt (dΛ (τ s)) (npos _).ne'
      (Eventually.of_forall Λτ)
  let L := Λ P
  have hL : 0 < L := by have := mono hP; rwa [Λ0] at this
  have τ0 : τ 0 = 0 := by have := τΛ 0; rwa [Λ0] at this
  have τL : τ L = P := τΛ P
  have τm : MapsTo τ (Icc 0 L) (Icc 0 P) := fun s hs => by
    have a : τ 0 ≤ τ s := e.symm.monotone hs.1
    have b : τ s ≤ τ L := e.symm.monotone hs.2
    rw [τ0] at a; rw [τL] at b; exact ⟨a, b⟩
  -- the curve and its unit tangent in the new parameter
  let y := fun s => x (τ s)
  let T := fun s => ((‖v (τ s)‖⁻¹ : ℝ) : ℂ) * v (τ s)
  have cT : Continuous T := by
    have : Continuous fun s => ‖v (τ s)‖⁻¹ := (cv.comp cτ).norm.inv₀ fun s => (npos _).ne'
    exact (continuous_ofReal.comp this).mul (cv.comp cτ)
  have dy (s) : HasDerivAt y (T s) s := by
    refine ((h.deriv (τ s)).scomp s (dτ s)).congr_deriv ?_
    rw [real_smul]
  have res := Curves.RotationIndex.rotation (γ := y) (T := T) (L := L) (θ := fun s => θ (τ s)) hL
    (fun s _ => (dy s).continuousAt.continuousWithinAt) cT.continuousOn (fun s _ => dy s)
    (by simp only [y, τ0, τL]; rw [← h.per 0, zero_add])
    (by simp only [T, τ0, τL]; rw [← h.vper 0, zero_add])
    (fun s hs t ht hst => by
      obtain ⟨n, hn⟩ := h.simple _ _ hst
      have m1 := τm (Ico_subset_Icc_self hs)
      have m2 := τm (Ico_subset_Icc_self ht)
      have l1 : τ s < P := by rw [← τL]; exact e.symm.strictMono hs.2
      have l2 : τ t < P := by rw [← τL]; exact e.symm.strictMono ht.2
      have a1 : (n:ℝ) * P < 1 * P := by rw [← hn]; linarith [m1.1]
      have a2 : (-1:ℝ) * P < n * P := by rw [← hn]; linarith [m2.1]
      have b1 := lt_of_mul_lt_mul_right a1 hP.le
      have b2 := lt_of_mul_lt_mul_right a2 hP.le
      have c1 : n < 1 := by exact_mod_cast b1
      have c2 : -1 < n := by exact_mod_cast b2
      have n0 : n = 0 := by omega
      rw [n0, Int.cast_zero, zero_mul, sub_eq_zero] at hn
      exact e.symm.injective hn.symm)
    (fun s _ => by
      simp only [T]
      rw [norm_mul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (npos _).ne'])
    (hθ.1.comp cτ.continuousOn τm)
    (fun s hs => by
      have := hθ.2 (τ s) (τm hs)
      have n : (‖v (τ s)‖ : ℂ) ≠ 0 := by exact_mod_cast (npos _).ne'
      simp only [T]
      rw [ofReal_inv, eq_comm, inv_mul_eq_iff_eq_mul₀ n]
      exact this)
  simpa only [τ0, τL] using res

/-- Step 2: polynomials in the two coordinates approximate a continuous function on a compact
set. -/
lemma weierstrass {K : Set ℂ} (hK : IsCompact K) {u : ℂ → ℝ} (hu : ContinuousOn u K) {ε : ℝ}
    (hε : 0 < ε) : ∃ p : MvPolynomial (Fin 2) ℝ,
      ∀ z ∈ K, |MvPolynomial.eval ![z.re, z.im] p - u z| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let c : Fin 2 → C(K, ℝ) := ![⟨fun z => (z:ℂ).re, by fun_prop⟩, ⟨fun z => (z:ℂ).im, by fun_prop⟩]
  let A : Subalgebra ℝ C(K, ℝ) := (MvPolynomial.aeval (R := ℝ) c).range
  have ev (p : MvPolynomial (Fin 2) ℝ) (z : K) :
      (MvPolynomial.aeval c p : C(K, ℝ)) z = MvPolynomial.eval ![(z:ℂ).re, (z:ℂ).im] p := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, mul_apply, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]
      fin_cases i <;> simp [c]
  have sep : A.SeparatesPoints := by
    intro z w hzw
    have mem (i : Fin 2) : (c i : K → ℝ) ∈ (fun f : C(K, ℝ) => (f : K → ℝ)) '' (A : Set C(K, ℝ)) :=
      ⟨c i, ⟨MvPolynomial.X i, MvPolynomial.aeval_X c i⟩, rfl⟩
    by_cases hr : (z:ℂ).re = (w:ℂ).re
    · exact ⟨_, mem 1, fun hi => hzw (Subtype.ext (Complex.ext hr (by simpa [c] using hi)))⟩
    · exact ⟨_, mem 0, fun h => hr (by simpa [c] using h)⟩
  obtain ⟨⟨_, p, rfl⟩, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    A sep (fun z : K => u z) (continuousOn_iff_continuous_domRestrict.1 hu) ε hε
  refine ⟨p, fun z hz => ?_⟩
  have := hg ⟨z, hz⟩
  rw [Real.norm_eq_abs] at this
  rw [← ev p ⟨z, hz⟩]
  exact this

lemma poly_smooth (p : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ 2 fun z : ℂ => MvPolynomial.eval ![z.re, z.im] p := by
  have h := AnalyticOnNhd.eval_continuousLinearMap' (𝕜 := ℝ) (E := ℂ) ![reCLM, imCLM] p
  have e : (fun z : ℂ => MvPolynomial.eval ![z.re, z.im] p) =
      fun z => MvPolynomial.eval (fun i => (![reCLM, imCLM] : Fin 2 → ℂ →L[ℝ] ℝ) i z) p := by
    funext z
    congr 2
    funext i
    fin_cases i <;> rfl
  rw [e, ← contDiffOn_univ]
  exact h.contDiffOn uniqueDiffOn_univ

/-- Step 3: `α₂ - i α₁`, where `α_j` is the derivative of the angle of `g` in the direction `j`. -/
noncomputable def field (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (((fderiv ℝ g z I / g z).im : ℝ) : ℂ) - (((fderiv ℝ g z 1 / g z).im : ℝ) : ℂ) * I

/-- The coordinates of this field are the ones in the text. -/
lemma field_coord (g : ℂ → ℂ) (z e : ℂ) : (fderiv ℝ g z e / g z).im =
    1 / ‖g z‖^2 * ((g z).re * (fderiv ℝ g z e).im - (g z).im * (fderiv ℝ g z e).re) := by
  rw [div_im, ← normSq_eq_norm_sq]; ring

lemma field_smooth {g : ℂ → ℂ} (hg : ContDiff ℝ 2 g) : ContDiffOn ℝ 1 (field g) {z | g z ≠ 0} := by
  intro z hz
  have d (e : ℂ) : ContDiffAt ℝ 1 (fun z => (((fderiv ℝ g z e / g z).im : ℝ) : ℂ)) z := by
    have h1 : ContDiffAt ℝ 1 (fun z => fderiv ℝ g z e) z :=
      ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).contDiffAt
    have h2 : ContDiffAt ℝ 1 g z := (hg.of_le (by norm_num)).contDiffAt
    have h3 : ContDiffAt ℝ 1 (fun z => fderiv ℝ g z e / g z) z := by
      simp only [div_eq_mul_inv]; exact h1.mul (h2.inv hz)
    exact ofRealCLM.contDiff.contDiffAt.comp z (imCLM.contDiff.contDiffAt.comp z h3)
  exact ((d I).sub ((d 1).mul contDiffAt_const)).contDiffWithinAt

/-- The divergence of this field is zero, because second derivatives commute. -/
lemma field_div {g : ℂ → ℂ} (hg : ContDiff ℝ 2 g) {z₀ : ℂ} (h0 : g z₀ ≠ 0) :
    divergence (field g) z₀ = 0 := by
  -- a smooth angle near the point
  let u := fun z => (log (g z / g z₀)).im
  have cg := hg.continuous
  have near : ∀ᶠ z in 𝓝 z₀, g z / g z₀ ∈ slitPlane := by
    have c : ContinuousAt (fun z => g z / g z₀) z₀ := by fun_prop
    refine c.eventually_mem (isOpen_slitPlane.mem_nhds ?_)
    rw [div_self h0]; exact one_mem_slitPlane
  have du : ∀ z, g z / g z₀ ∈ slitPlane → ∀ e, fderiv ℝ u z e = (fderiv ℝ g z e / g z).im := by
    intro z hz e
    have h1 := (hg.differentiable (by norm_num) z).hasFDerivAt
    have h2 : HasFDerivAt (fun z => g z / g z₀) ((g z₀)⁻¹ • fderiv ℝ g z) z := by
      have := h1.const_smul (g z₀)⁻¹
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
      simp [div_eq_inv_mul]
    have h3 := imCLM.hasFDerivAt.comp z ((hasStrictFDerivAt_log_real hz).hasFDerivAt.comp z h2)
    have hgz : g z ≠ 0 := by
      intro e'; rw [e', zero_div] at hz; simp at hz
    have h4 : fderiv ℝ u z = _ := h3.fderiv
    rw [h4]
    change ((g z / g z₀)⁻¹ * ((g z₀)⁻¹ * fderiv ℝ g z e)).im = _
    congr 1
    field_simp
  have cu : ContDiffAt ℝ 2 u z₀ := by
    have h1 : ContDiffAt ℝ 2 (fun z => g z / g z₀) z₀ := hg.contDiffAt.div_const _
    exact imCLM.contDiff.contDiffAt.comp z₀
      (((contDiffAt_log near.self_of_nhds).restrict_scalars ℝ).comp z₀ h1)
  have dd : DifferentiableAt ℝ (fderiv ℝ u) z₀ :=
    (cu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have sym := cu.isSymmSndFDerivAt (by simp) 1 I
  have part (e d : ℂ) : fderiv ℝ (fun z => (fderiv ℝ g z e / g z).im) z₀ d =
      fderiv ℝ (fderiv ℝ u) z₀ d e := by
    have ev : (fun z => (fderiv ℝ g z e / g z).im) =ᶠ[𝓝 z₀] fun z => fderiv ℝ u z e :=
      near.mono fun z hz => (du z hz e).symm
    rw [ev.fderiv_eq]
    have := dd.hasFDerivAt.clm_apply (hasFDerivAt_const e z₀)
    rw [this.fderiv]; simp
  have diffe (e : ℂ) : DifferentiableAt ℝ (fun z => (fderiv ℝ g z e / g z).im) z₀ := by
    have ev : (fun z => (fderiv ℝ g z e / g z).im) =ᶠ[𝓝 z₀] fun z => fderiv ℝ u z e :=
      near.mono fun z hz => (du z hz e).symm
    exact (dd.clm_apply (differentiableAt_const e)).congr_of_eventuallyEq ev
  have hF : HasFDerivAt (field g)
      (ofRealCLM.comp (fderiv ℝ (fun z => (fderiv ℝ g z I / g z).im) z₀) -
        (ofRealCLM.comp (fderiv ℝ (fun z => (fderiv ℝ g z 1 / g z).im) z₀)).smulRight I) z₀ := by
    have a := ofRealCLM.hasFDerivAt.comp z₀ (diffe I).hasFDerivAt
    have b := ofRealCLM.hasFDerivAt.comp z₀ (diffe 1).hasFDerivAt
    exact a.sub (b.smul_const I)
  rw [divergence, hF.fderiv]
  simp [part, sym]

/-- A curve without zeros has a continuous angle, and its change is an integral. -/
lemma angle {u w : ℝ → ℂ} (du : ∀ t, HasDerivAt u (w t) t) (cw : Continuous w)
    (n : ∀ t, u t ≠ 0) (P : ℝ) :
    ∃ θ : ℝ → ℝ, IsAngle u P θ ∧ θ P - θ 0 = ∫ t in (0:ℝ)..P, (w t / u t).im := by
  have cu : Continuous u := continuous_iff_continuousAt.2 fun t => (du t).continuousAt
  have cq : Continuous fun t => w t / u t := cw.div cu n
  have pr := intervalIntegral.continuous_primitive (μ := volume)
    (fun a b => cq.intervalIntegrable a b) 0
  let F := fun t => log (u 0) + ∫ s in (0:ℝ)..t, w s / u s
  have F0 : F 0 = log (u 0) := by simp [F]
  have eF (t) (ht : t ∈ Icc 0 P) : exp (F t) = u t := by
    have A : Arc u w 0 t := ⟨ht.1, cw.continuousOn, fun s _ => (du s).hasDerivWithinAt⟩
    have := A.exp (w := 0) (by rintro ⟨s, -, e⟩; exact n s e)
    simp only [arcInt, sub_zero] at this
    simp only [F]
    rw [Complex.exp_add, this, exp_log (n 0), mul_div_cancel₀ _ (n 0)]
  refine ⟨fun t => (F t).im, ⟨(continuous_im.comp (continuous_const.add pr)).continuousOn,
    fun t ht => ?_⟩, ?_⟩
  · have e := eF t ht
    have nr : ‖u t‖ = Real.exp (F t).re := by rw [← e, norm_exp]
    rw [nr, ofReal_exp, ← Complex.exp_add, re_add_im, e]
  · change (F P).im - (F 0).im = _
    rw [F0]
    have := imCLM.intervalIntegral_comp_comm (cq.intervalIntegrable (μ := volume) 0 P)
    simp only [imCLM_apply] at this
    rw [this]; simp [F]

/-- Step 2: a smooth field `g` near `f`, with `⟨g, f⟩ > 0` on the compact set. -/
lemma approx {K : Set ℂ} (hK : IsCompact K) (ne : K.Nonempty) {f : ℂ → ℂ} (hf : ContinuousOn f K)
    (h0 : ∀ z ∈ K, f z ≠ 0) : ∃ g : ℂ → ℂ, ContDiff ℝ 2 g ∧
      ∀ z ∈ K, g z ≠ 0 ∧ g z / f z ∈ slitPlane := by
  obtain ⟨z₀, hz₀, min⟩ := hK.exists_isMinOn ne hf.norm
  have hm : 0 < ‖f z₀‖ := norm_pos_iff.2 (h0 z₀ hz₀)
  obtain ⟨p, hp⟩ := weierstrass hK (continuous_re.comp_continuousOn hf) (half_pos hm)
  obtain ⟨q, hq⟩ := weierstrass hK (continuous_im.comp_continuousOn hf) (half_pos hm)
  let g : ℂ → ℂ := fun z => ((MvPolynomial.eval ![z.re, z.im] p : ℝ) : ℂ) +
    ((MvPolynomial.eval ![z.re, z.im] q : ℝ) : ℂ) * I
  refine ⟨g, (ofRealCLM.contDiff.comp (poly_smooth p)).add
    ((ofRealCLM.contDiff.comp (poly_smooth q)).mul contDiff_const), fun z hz => ?_⟩
  have near : ‖g z - f z‖ < ‖f z‖ := by
    refine lt_of_lt_of_le ?_ (min hz)
    have a := norm_le_abs_re_add_abs_im (g z - f z)
    have b := hp z hz
    have c := hq z hz
    have e1 : (g z - f z).re = MvPolynomial.eval ![z.re, z.im] p - (f z).re := by simp [g]
    have e2 : (g z - f z).im = MvPolynomial.eval ![z.re, z.im] q - (f z).im := by simp [g]
    rw [e1, e2] at a
    simp only [Function.comp_apply] at b c
    linarith
  have nf := h0 z hz
  have close : ‖g z / f z - 1‖ < 1 := by
    rw [div_sub_one nf, norm_div, div_lt_one (norm_pos_iff.2 nf)]; exact near
  refine ⟨fun e => ?_, .inl ?_⟩
  · rw [e, zero_sub, norm_neg] at near; exact lt_irrefl _ near
  · have := (abs_le.1 (abs_re_le_norm (g z / f z - 1))).1
    rw [sub_re, one_re] at this
    linarith

/-- Step 3: the line integral of the angle of `g` is the flux of the field. -/
lemma integrand (g : ℂ → ℂ) (z v : ℂ) :
    (field g z).re * v.im - (field g z).im * v.re = (fderiv ℝ g z v / g z).im := by
  have e : v = v.re • (1:ℂ) + v.im • I := by simp [re_add_im]
  have : fderiv ℝ g z v / g z =
      (v.re : ℂ) * (fderiv ℝ g z 1 / g z) + (v.im : ℂ) * (fderiv ℝ g z I / g z) := by
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, real_smul, real_smul]; ring
  rw [this, add_im, im_ofReal_mul, im_ofReal_mul]
  simp [field]; ring

variable {f : ℂ → ℂ} {U : Set ℂ} {x : ℝ → ℂ} {P : ℝ}

/-- Steps 2 to 4: without a zero inside, some continuous angle of `f` would not change. -/
lemma noTurn (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hx : IsSol f U x univ)
    (nc : ∃ s t, x s ≠ x t) (hP : IsPeriod x P) (sub : insideOf x P ⊆ U)
    (h0 : ∀ p ∈ insideOf x P, f p ≠ 0) :
    ∃ θ, IsAngle (fun t => f (x t)) P θ ∧ θ P - θ 0 = 0 := by
  have h := curve hU hf hx nc hP
  obtain ⟨ε, -, -, D, -, rfl, -, -, -, cK, fl, -⟩ := (inside hU hf).1 x P hx nc hP
  have dx (t : ℝ) : deriv x t = f (x t) := (h.deriv t).deriv
  have KU : insideOf x P ∪ range x ⊆ U :=
    union_subset sub (by rintro _ ⟨t, rfl⟩; exact (hx t trivial).1)
  have xK (t : ℝ) : x t ∈ insideOf x P ∪ range x := .inr ⟨t, rfl⟩
  have K0 : ∀ z ∈ insideOf x P ∪ range x, f z ≠ 0 := by
    rintro z (hz | ⟨t, rfl⟩)
    exacts [h0 z hz, h.ne t]
  obtain ⟨g, cg, hg⟩ := approx cK ⟨_, xK 0⟩ (hf.continuousOn.mono KU) K0
  have dg : Differentiable ℝ g := cg.differentiable (by norm_num)
  have cx : Continuous x := continuous_iff_continuousAt.2 fun t => (h.deriv t).continuousAt
  -- Step 3
  obtain ⟨θ₁, ⟨c₁, a₁⟩, ch⟩ := angle (u := fun t => g (x t))
    (w := fun t => fderiv ℝ g (x t) (f (x t)))
    (fun t => (dg (x t)).hasFDerivAt.comp_hasDerivAt t (h.deriv t))
    (((cg.continuous_fderiv (by norm_num)).comp cx).clm_apply h.cont)
    (fun t => (hg _ (xK t)).1) P
  have zero : θ₁ P - θ₁ 0 = 0 := by
    have := (fl {z | g z ≠ 0} (field g) (isOpen_ne_fun cg.continuous continuous_const)
      (fun z hz => (hg z hz).1) (field_smooth cg)).2
    simp only [dx, integrand] at this
    rw [ch, this, setIntegral_congr_fun (g := fun _ => (0:ℝ)) ?_ fun z hz =>
      field_div cg (hg z (.inl hz)).1]
    · simp
    · exact ((inside hU hf).1 x P hx nc hP).elim fun _ r => by
        obtain ⟨-, -, D, -, rfl, o, -⟩ := r
        exact o.measurableSet
  -- Step 2: the angle between the two fields is less than a right angle
  let δ := fun t => arg (g (x t) / f (x t))
  have cδ : Continuous δ := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have q : ContinuousAt (fun t => g (x t) / f (x t)) t :=
      ((cg.continuous.comp cx).div h.cont h.ne).continuousAt
    exact ContinuousAt.comp (f := fun t => g (x t) / f (x t)) (continuousAt_arg (hg _ (xK t)).2) q
  refine ⟨fun t => θ₁ t - δ t, ⟨c₁.sub cδ.continuousOn, fun t ht => ?_⟩, ?_⟩
  · have e₁ := a₁ t ht
    have e₂ := norm_mul_exp_arg_mul_I (g (x t) / f (x t))
    have nf := h.ne t
    have ng := (hg _ (xK t)).1
    have nn : ((‖g (x t)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 ng).ne'
    have nn' : ((‖f (x t)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 nf).ne'
    have E := Complex.exp_ne_zero (δ t * I)
    change ((‖g (x t) / f (x t)‖ : ℝ) : ℂ) * exp (δ t * I) = _ at e₂
    rw [norm_div, ofReal_div, div_mul_eq_mul_div, div_eq_div_iff nn' nf] at e₂
    simp only at e₁
    change f (x t) = ‖f (x t)‖ * exp (((θ₁ t - δ t : ℝ) : ℂ) * I)
    rw [ofReal_sub, sub_mul, Complex.exp_sub, mul_div_assoc', eq_div_iff E]
    refine mul_left_cancel₀ nn ?_
    calc _ = (‖g (x t)‖ : ℂ) * exp (δ t * I) * f (x t) := by ring
      _ = g (x t) * ‖f (x t)‖ := e₂
      _ = (‖g (x t)‖ * exp (θ₁ t * I)) * ‖f (x t)‖ := by rw [← e₁]
      _ = _ := by ring
  · have : δ P = δ 0 := by simp only [δ]; rw [← h.per 0, zero_add]
    change θ₁ P - δ P - (θ₁ 0 - δ 0) = 0
    rw [this]; linarith

/-- Part (b). -/
lemma zeroInside (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hx : IsSol f U x univ)
    (nc : ∃ s t, x s ≠ x t) (hP : IsPeriod x P) (sub : insideOf x P ⊆ U) :
    ∃ p ∈ insideOf x P, f p = 0 := by
  by_contra! h0
  obtain ⟨θ, hθ, e⟩ := noTurn hU hf hx nc hP sub h0
  have := turns (curve hU hf hx nc hP) hθ
  rw [e] at this
  have := Real.pi_pos
  rcases ‹_ ∨ _› with h | h <;> linarith

/-- `ana.plane-flows.index.proof`: a continuous angle of the field along a closed orbit exists,
and each one changes by `2π` or `-2π` in a period (a); there is a zero inside the orbit (b); and a
field without zeros on the whole plane has no closed orbits. -/
theorem index :
    (∀ (f : ℂ → ℂ) (U : Set ℂ), IsOpen U → ContDiffOn ℝ 1 f U → ∀ (x : ℝ → ℂ) (P : ℝ),
      IsSol f U x univ → (∃ s t, x s ≠ x t) → IsPeriod x P → insideOf x P ⊆ U →
        ((∃ θ, IsAngle (fun t => f (x t)) P θ) ∧ ∀ θ, IsAngle (fun t => f (x t)) P θ →
          θ P - θ 0 = 2 * Real.pi ∨ θ P - θ 0 = -(2 * Real.pi)) ∧
        ∃ p ∈ insideOf x P, f p = 0) ∧
    (∀ f : ℂ → ℂ, ContDiff ℝ 1 f → (∀ z, f z ≠ 0) → ∀ γ, ¬ ClosedOrbit f univ γ) := by
  refine ⟨fun f U hU hf x P hx nc hP sub => ⟨⟨?_, fun θ => turns (curve hU hf hx nc hP)⟩,
    zeroInside hU hf hx nc hP sub⟩, ?_⟩
  · have h := curve hU hf hx nc hP
    have xU (t : ℝ) : x t ∈ U := (hx t trivial).1
    have cx : Continuous x := continuous_iff_continuousAt.2 fun t => (h.deriv t).continuousAt
    have cd : Continuous fun t => fderiv ℝ f (x t) :=
      (hf.continuousOn_fderiv_of_isOpen hU le_rfl).comp_continuous cx xU
    obtain ⟨θ, hθ, -⟩ := angle (u := fun t => f (x t)) (w := fun t => fderiv ℝ f (x t) (f (x t)))
      (fun t => (((hf.contDiffAt (hU.mem_nhds (xU t))).differentiableAt one_ne_zero).hasFDerivAt
        ).comp_hasDerivAt t (h.deriv t)) (cd.clm_apply h.cont) h.ne P
    exact ⟨θ, hθ⟩
  · rintro f hf h0 γ ⟨x, hx, per, nc, -⟩
    obtain ⟨P, hP, -⟩ := hx.period isOpen_univ hf.contDiffOn per nc
    obtain ⟨p, -, e⟩ := zeroInside isOpen_univ hf.contDiffOn hx nc hP (subset_univ _)
    exact h0 p e

end Arche.Lessons.PlaneFlows.Index

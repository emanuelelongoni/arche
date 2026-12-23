import Arche.Lessons.RiemannSurfaces.Forms
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
The first step of the theorem that the residues add up to zero: an integral over the plane that
gives the residues of a meromorphic function.
-/

open Set Filter Metric Function MeasureTheory
open scoped Topology ContDiff

noncomputable section
namespace Arche.Lessons.RiemannSurfaces.ResiduesPlane
open Forms

/-- The derivative `½ (χ_x + i χ_y)`. -/
def dbar (u : ℂ → ℂ) (z : ℂ) : ℂ := (1 / 2) * (fderiv ℝ u z 1 + Complex.I * fderiv ℝ u z Complex.I)

variable {u v g : ℂ → ℂ} {z p : ℂ}

lemma dbar_congr (h : u =ᶠ[𝓝 z] v) : dbar u z = dbar v z := by simp only [dbar, h.fderiv_eq]

lemma dbar_zero (h : u =ᶠ[𝓝 z] fun _ => p) : dbar u z = 0 := by
  rw [dbar_congr h]; simp [dbar]

lemma dbar_add (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    dbar (fun z => u z + v z) z = dbar u z + dbar v z := by
  simp only [dbar, fderiv_fun_add hu hv, add_apply]; ring

lemma dbar_smul (hu : DifferentiableAt ℝ u z) (c : ℂ) :
    dbar (fun z => c * u z) z = c * dbar u z := by
  simp only [dbar, fderiv_const_mul hu, smul_apply, smul_eq_mul]; ring

lemma dbar_sum {ι : Type*} (s : Finset ι) {u : ι → ℂ → ℂ}
    (hu : ∀ i ∈ s, DifferentiableAt ℝ (u i) z) :
    dbar (fun z => ∑ i ∈ s, u i z) z = ∑ i ∈ s, dbar (u i) z := by
  simp only [dbar, fderiv_fun_sum hu, sum_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]

/-- `(u g)_{\bar z} = u_{\bar z} g` for a holomorphic function `g`. -/
lemma dbar_mul (hu : DifferentiableAt ℝ u z) (hg : DifferentiableAt ℂ g z) :
    dbar (fun z => u z * g z) z = dbar u z * g z := by
  have hg' := hg.hasFDerivAt.restrictScalars ℝ
  have e1 : fderiv ℝ g z Complex.I = Complex.I * fderiv ℝ g z 1 := by
    rw [hg'.fderiv]
    simp
  simp only [dbar, fderiv_fun_mul hu hg'.differentiableAt, add_apply,
    smul_apply, smul_eq_mul, e1]
  linear_combination (1 / 2) * u z * fderiv ℝ g z 1 * Complex.I_mul_I

/-- `(h ∘ τ)_{\bar w} = \overline{τ'} h_{\bar z}(τ)`. -/
lemma dbar_comp {h τ : ℂ → ℂ} (hh : DifferentiableAt ℝ h (τ z)) (hτ : DifferentiableAt ℂ τ z) :
    dbar (fun z => h (τ z)) z = (starRingEnd ℂ) (deriv τ z) * dbar h (τ z) := by
  have h1 := hh.hasFDerivAt.comp z (hτ.hasFDerivAt.restrictScalars ℝ)
  have h2 : fderiv ℝ (fun z => h (τ z)) z = _ := h1.fderiv
  have h3 (c : ℂ) : fderiv ℂ τ z c = (c * deriv τ z) := by
    simp
  have h4 (c : ℂ) : fderiv ℝ h (τ z) c =
      c.re * fderiv ℝ h (τ z) 1 + c.im * fderiv ℝ h (τ z) Complex.I := by
    conv_lhs => rw [show c = c.re • (1 : ℂ) + c.im • Complex.I by simp]
    rw [map_add, map_smul, map_smul]; simp
  simp only [dbar, h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', h3]
  rw [h4 (1 * _), h4 (Complex.I * _)]
  generalize deriv τ z = c
  apply Complex.ext <;> simp <;> ring

lemma dbar_cont (hu : ContDiff ℝ 1 u) : Continuous (dbar u) := by
  have := hu.continuous_fderiv (by simp)
  unfold dbar
  fun_prop

lemma dbar_supp : tsupport (dbar u) ⊆ tsupport u := by
  refine closure_minimal (fun z hz => ?_) isClosed_closure
  by_contra h
  exact hz (dbar_zero (notMem_tsupport_iff_eventuallyEq.mp h))

/-- The integral of `u_x` and of `u_y` is `0`. -/
lemma integral_dbar (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) : ∫ z, dbar u z = 0 := by
  have I (w : ℂ) : Integrable (fun z => fderiv ℝ u z w) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (hc.fderiv_apply ℝ w)
    have := hu.continuous_fderiv (by simp); fun_prop
  have k (w : ℂ) : ∫ z, fderiv ℝ u z w = 0 := by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : ℂ => (1 : ℂ)) (g := u) (v := w) (by simp) (by simpa using I w)
      (by simpa using hu.continuous.integrable_of_hasCompactSupport hc)
      (fun _ _ => differentiableAt_const _) (fun z _ => hu.differentiable (by simp) z)
    simpa using this
  simp only [dbar]
  rw [integral_const_mul, integral_add (I _) ((I _).const_mul _), integral_const_mul, k, k]
  simp

/-- A product with a function that is continuous on the support. -/
lemma cont_mul (hu : Continuous u) (hg : ∀ z ∈ tsupport u, ContinuousAt g z) :
    Continuous fun z => u z * g z := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases h : z ∈ tsupport u
  · exact hu.continuousAt.mul (hg z h)
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [hy]

lemma int_mul (hu : Continuous u) (hc : HasCompactSupport u)
    (hg : ∀ z ∈ tsupport u, ContinuousAt g z) : Integrable fun z => u z * g z :=
  (cont_mul hu hg).integrable_of_hasCompactSupport hc.mul_right

/-- The case without poles. -/
lemma no_poles (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hg : ∀ z ∈ tsupport u, AnalyticAt ℂ g z) :
    Integrable (fun z => dbar u z * g z) ∧ ∫ z, dbar u z * g z = 0 := by
  have hc' : HasCompactSupport (dbar u) := hc.of_isClosed_subset isClosed_closure dbar_supp
  refine ⟨int_mul (dbar_cont hu) hc' fun z hz => (hg z (dbar_supp hz)).continuousAt, ?_⟩
  have e (z : ℂ) : dbar u z * g z = dbar (fun z => u z * g z) z := by
    by_cases h : z ∈ tsupport u
    · exact (dbar_mul (hu.differentiable (by simp) z) (hg z h).differentiableAt).symm
    · have h0 := notMem_tsupport_iff_eventuallyEq.mp h
      rw [dbar_zero (p := 0) h0, dbar_zero (p := 0), zero_mul]
      filter_upwards [h0] with y hy
      simp [hy]
  simp only [e]
  refine integral_dbar (contDiff_iff_contDiffAt.mpr fun z => ?_) hc.mul_right
  by_cases h : z ∈ tsupport u
  · exact hu.contDiffAt.mul ((hg z h).contDiffAt.restrict_scalars ℝ)
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [hy]

/-! ### The function `θ_p` -/

/-- The smooth step from `1` to `0`, as a function of `t = r²`. -/
def cut (R t : ℝ) : ℝ := Real.smoothTransition (2 - 2 * t / R ^ 2)

/-- The function `θ_p` of `r = |z - p|`: `1` near `p` and `0` for `r ≥ R`. -/
def θ (p : ℂ) (R : ℝ) (z : ℂ) : ℂ := (cut R (‖z - p‖ ^ 2) : ℝ)

variable {R : ℝ}

lemma cut_diff : ContDiff ℝ 1 (cut R) := by
  have : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  exact this.comp (by fun_prop)

lemma cut_zero (hR : 0 < R) {t : ℝ} (ht : R ^ 2 ≤ t) : cut R t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 1 ≤ t / R ^ 2 := by rw [one_le_div (by positivity)]; exact ht
  rw [mul_div_assoc]; linarith

lemma cut_one (hR : 0 < R) {t : ℝ} (ht : t ≤ R ^ 2 / 2) : cut R t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : t / R ^ 2 ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [mul_div_assoc]; linarith

lemma θ_diff : ContDiff ℝ 1 (θ p R) := by
  have h : ContDiff ℝ 1 fun z : ℂ => ‖z - p‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  exact Complex.ofRealCLM.contDiff.comp (cut_diff.comp h)

lemma θ_near (hR : 0 < R) : θ p R =ᶠ[𝓝 p] fun _ => 1 := by
  have : Continuous fun z : ℂ => ‖z - p‖ ^ 2 := by fun_prop
  have h0 : ‖p - p‖ ^ 2 < R ^ 2 / 2 := by
    rw [sub_self, norm_zero, zero_pow two_ne_zero]; positivity
  have := this.continuousAt.eventually_lt continuousAt_const h0
  filter_upwards [this] with z hz
  have hz : ‖z - p‖ ^ 2 < R ^ 2 / 2 := hz
  simp [θ, cut_one hR hz.le]

lemma θ_supp (hR : 0 < R) : tsupport (θ p R) ⊆ closedBall p R := by
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  by_contra h
  rw [mem_closedBall_iff_norm, not_le] at h
  exact hz (by simp [θ, cut_zero hR (pow_le_pow_left₀ hR.le h.le 2)])

/-- `(θ_p)_{\bar z} = ½ θ_p'(r) e^{iφ}`; here `½ θ_p'(r) = r cut'(r²)`. -/
lemma dbar_θ (z : ℂ) : dbar (θ p R) z = (deriv (cut R) (‖z - p‖ ^ 2) : ℝ) * (z - p) := by
  have h1 : HasFDerivAt (fun z : ℂ => ‖z - p‖ ^ 2) (2 • (innerSL ℝ (z - p))) z := by
    have := (hasStrictFDerivAt_norm_sq (z - p)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const p)
    exact this
  have h2 := (cut_diff (R := R)).differentiable (by simp) (‖z - p‖ ^ 2)
  have h3 := Complex.ofRealCLM.hasFDerivAt.comp z (h2.hasDerivAt.comp_hasFDerivAt z h1)
  have h4 : fderiv ℝ (θ p R) z = _ := h3.fderiv
  simp only [dbar, h4]
  generalize deriv (cut R) (‖z - p‖ ^ 2) = c
  apply Complex.ext <;> simp [Complex.inner] <;> ring

lemma polar_circle (p : ℂ) (r φ : ℝ) :
    p + Complex.polarCoord.symm (r, φ) = circleMap p r φ := by
  simp [circleMap, Complex.exp_mul_I]

lemma mass (hR : 0 < R) : ∫ r in Ioi (0 : ℝ), deriv (cut R) (r ^ 2) * r = -(1 / 2) := by
  have hd (r : ℝ) : HasDerivAt (fun r => cut R (r ^ 2) / 2) (deriv (cut R) (r ^ 2) * r) r := by
    have h2 := (cut_diff (R := R)).differentiable (by simp) (r ^ 2)
    have := (h2.hasDerivAt.comp r (hasDerivAt_pow 2 r)).div_const 2
    refine this.congr_deriv ?_
    simp; ring
  have z {r : ℝ} (h : R < r) : deriv (cut R) (r ^ 2) = 0 := by
    have : cut R =ᶠ[𝓝 (r ^ 2)] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds (pow_lt_pow_left₀ h hR.le two_ne_zero)] with t ht
      exact cut_zero hR (le_of_lt ht)
    rw [this.deriv_eq]; simp
  have ci : IntegrableOn (fun r => deriv (cut R) (r ^ 2) * r) (Ioi 0) := by
    have c : Continuous fun r => deriv (cut R) (r ^ 2) * r :=
      (((cut_diff (R := R)).continuous_deriv (by simp)).comp (continuous_pow 2)).mul continuous_id
    refine ((c.integrableOn_Icc (a := 0) (b := R)).of_forall_sdiff_eq_zero measurableSet_Ioi ?_)
    intro r ⟨h1, h2⟩
    have : R < r := by by_contra h; exact h2 ⟨le_of_lt h1, not_lt.mp h⟩
    simp [z this]
  have lim : Tendsto (fun r => cut R (r ^ 2) / 2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R] with r hr
    rw [cut_zero hR (pow_le_pow_left₀ hR.le hr 2)]; simp
  rw [integral_Ioi_of_hasDerivAt_of_tendsto (hd 0).continuousAt.continuousWithinAt
    (fun r _ => hd r) ci lim, cut_one hR (by simp; positivity)]
  norm_num

/-- The integral for `θ_p` in polar coordinates. -/
lemma one_pole (hR : 0 < R) {c : ℂ}
    (hg : ∀ z ∈ closedBall p R, z ≠ p → AnalyticAt ℂ g z)
    (hc : ∀ r ∈ Ioo 0 R, (∮ z in C(p, r), g z) = 2 * Real.pi * Complex.I * c) :
    Integrable (fun z => dbar (θ p R) z * g z) ∧
      ∫ z, dbar (θ p R) z * g z = -Real.pi * c := by
  have hs : tsupport (dbar (θ p R)) ⊆ closedBall p R := dbar_supp.trans (θ_supp hR)
  have hp : p ∉ tsupport (dbar (θ p R)) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [eventually_eventually_nhds.mpr (θ_near (p := p) hR)] with z hz
    exact dbar_zero hz
  have hcs : HasCompactSupport (dbar (θ p R)) :=
    (isCompact_closedBall p R).of_isClosed_subset isClosed_closure hs
  have hgc : ∀ z ∈ tsupport (dbar (θ p R)), ContinuousAt g z := fun z hz =>
    (hg z (hs hz) fun h => hp (h ▸ hz)).continuousAt
  refine ⟨int_mul (dbar_cont θ_diff) hcs hgc, ?_⟩
  set G := fun z => dbar (θ p R) z * g z with hG
  have cG : Continuous G := cont_mul (dbar_cont θ_diff) hgc
  have zG {r φ : ℝ} (hr : R < r) : G (circleMap p r φ) = 0 := by
    have : circleMap p r φ ∉ tsupport (dbar (θ p R)) := fun h => by
      have := hs h
      rw [mem_closedBall_iff_norm, circleMap_sub_center, norm_circleMap_zero,
        abs_of_pos (hR.trans hr)] at this
      linarith
    simp [hG, image_eq_zero_of_notMem_tsupport this]
  rw [← integral_add_left_eq_self G p, ← Complex.integral_comp_polarCoord_symm,
    polarCoord_target, Measure.volume_eq_prod, setIntegral_prod]
  · rw [show (-(Real.pi : ℂ) * c) = ((-(1 / 2) : ℝ) : ℂ) * (2 * Real.pi * c) by push_cast; ring,
      ← mass hR, ← integral_complex_ofReal, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : 0 < r := hr
    simp only [polar_circle]
    have e (φ : ℝ) : r • G (circleMap p r φ) = ((deriv (cut R) (r ^ 2) * r : ℝ) : ℂ) *
        (Complex.I⁻¹ * (deriv (circleMap p r) φ • g (circleMap p r φ))) := by
      simp only [hG, dbar_θ, circleMap_sub_center, norm_circleMap_zero, deriv_circleMap,
        smul_eq_mul, Complex.real_smul, sq_abs]
      push_cast
      field_simp
    simp only [e]
    rw [integral_const_mul]
    by_cases hrR : r < R
    · congr 1
      rw [integral_const_mul]
      have per : Function.Periodic (fun φ => deriv (circleMap p r) φ • g (circleMap p r φ))
          (2 * Real.pi) := fun φ => by
        simp only [deriv_circleMap, periodic_circleMap p r φ, periodic_circleMap 0 r φ]
      have := per.intervalIntegral_add_eq (-Real.pi) 0
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at this
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
        (by linarith [Real.pi_pos]), this]
      have h := hc r ⟨hr, hrR⟩
      rw [circleIntegral] at h
      rw [h]
      field_simp
    · have : deriv (cut R) (r ^ 2) = 0 := by
        have h0 : ∀ t ∈ Ici (R ^ 2), cut R t = 0 := fun t ht => cut_zero hR ht
        have hd := (cut_diff (R := R)).differentiable (by simp) (r ^ 2)
        have hm : r ^ 2 ∈ Ici (R ^ 2) := pow_le_pow_left₀ hR.le (not_lt.mp hrR) 2
        rw [← hd.derivWithin (uniqueDiffOn_Ici _ _ hm), derivWithin_congr h0 (h0 _ hm)]
        simp
      simp [this]
  · have c : Continuous fun q : ℝ × ℝ => q.1 • G (p + Complex.polarCoord.symm q) := by
      have : Continuous fun q : ℝ × ℝ => p + Complex.polarCoord.symm q := by
        simp only [Complex.polarCoord_symm_apply]; fun_prop
      exact continuous_fst.smul (cG.comp this)
    refine (c.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := 0) (b := R)).prod (isCompact_Icc (a := -Real.pi)
        (b := Real.pi)))).of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    intro ⟨r, φ⟩ ⟨h1, h2⟩
    have : R < r := by
      by_contra h
      exact h2 ⟨⟨le_of_lt h1.1, not_lt.mp h⟩, ⟨h1.2.1.le, h1.2.2.le⟩⟩
    change r • G (p + Complex.polarCoord.symm (r, φ)) = 0
    rw [polar_circle, zG this, smul_zero]

/-- Step 1. Let `χ` be continuously differentiable, `0` outside a compact set and constant near each
point of the finite set `S`, and let `g` be meromorphic, and holomorphic on the support of `χ`
except at the points of `S`. Then the integral of `χ_{\bar z} g` is `-π ∑ χ(p) Res_p g`. -/
theorem stepOne {χ : ℂ → ℂ} (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (S : Finset ℂ)
    (hg : ∀ z ∈ tsupport χ, z ∉ S → AnalyticAt ℂ g z) (hm : ∀ p ∈ S, MeromorphicAt g p)
    (hS : ∀ p ∈ S, χ =ᶠ[𝓝 p] fun _ => χ p) :
    Integrable (fun z => dbar χ z * g z) ∧
      ∫ z, dbar χ z * g z = -Real.pi * ∑ p ∈ S, χ p * resAt g p := by
  -- the discs around the poles
  have ex : ∀ p ∈ S, ∃ R > 0, (∀ z ∈ closedBall p R, z ≠ p → AnalyticAt ℂ g z) ∧
      (∀ r ∈ Ioo 0 R, (∮ z in C(p, r), g z) = 2 * Real.pi * Complex.I * resAt g p) ∧
      ∀ q ∈ S, q ≠ p → q ∉ closedBall p R := by
    intro p hp
    have h1 := eventually_nhdsWithin_iff.mp (hm p hp).eventually_analyticAt
    have h2 : ∀ᶠ z in 𝓝 p, z ∉ (S.erase p : Set ℂ) :=
      (S.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨a, ha, h3⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and h2)
    obtain ⟨b, hb, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (circle (resAt_spec (hm p hp)))
    have hb : 0 < b := hb
    have sub : closedBall p (min (a / 2) b) ⊆ ball p a :=
      closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))
    refine ⟨min (a / 2) b, by positivity, fun z hz hn => (h3 z (sub hz)).1 hn,
      fun r hr => h4 ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩, fun q hq hn hb => ?_⟩
    exact (h3 q (sub hb)).2 (by simp [hq, hn])
  choose! R hR hgR hcR hdR using ex
  let v := fun z => χ z - ∑ p ∈ S, χ p * θ p (R p) z
  have dv : ContDiff ℝ 1 v :=
    hχ.sub (ContDiff.sum fun p _ => contDiff_const.mul θ_diff)
  have vn {q : ℂ} (hq : q ∈ S) : v =ᶠ[𝓝 q] fun _ => 0 := by
    have o : ∀ᶠ z in 𝓝 q, ∀ p ∈ S, p ≠ q → θ p (R p) z = 0 := by
      rw [Filter.eventually_all_finset]
      intro p hp
      by_cases hn : p = q
      · exact .of_forall fun z h => absurd hn h
      · have : q ∉ tsupport (θ p (R p)) := fun h =>
          hdR p hp q hq (Ne.symm hn) (θ_supp (hR p hp) h)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp this] with z hz _
        exact hz
    filter_upwards [hS q hq, θ_near (hR q hq), o] with z h1 h2 h3
    simp only [v]
    rw [Finset.sum_eq_single q (fun p hp hn => by rw [h3 p hp hn, mul_zero])
      (fun h => absurd hq h), h1, h2, mul_one, sub_self]
  let K := tsupport χ ∪ ⋃ p ∈ S, closedBall p (R p)
  have cK : IsCompact K := by
    refine IsCompact.union hc ?_
    exact S.finite_toSet.isCompact_biUnion fun p _ => isCompact_closedBall _ _
  have sK : tsupport v ⊆ K := by
    refine closure_minimal (fun z hz => ?_) cK.isClosed
    by_contra h
    simp only [K, mem_union, mem_iUnion, not_or, not_exists] at h
    refine hz ?_
    simp only [v]
    rw [image_eq_zero_of_notMem_tsupport h.1, Finset.sum_eq_zero, sub_zero]
    intro p hp
    rw [image_eq_zero_of_notMem_tsupport fun hh => h.2 p hp (θ_supp (hR p hp) hh), mul_zero]
  have av : ∀ z ∈ tsupport v, AnalyticAt ℂ g z := by
    intro z hz
    have hn : z ∉ S := fun h => (notMem_tsupport_iff_eventuallyEq.mpr (vn h)) hz
    rcases sK hz with h | h
    · exact hg z h hn
    · simp only [mem_iUnion] at h
      obtain ⟨p, hp, h⟩ := h
      exact hgR p hp z h fun e => hn (e ▸ hp)
  obtain ⟨i0, e0⟩ := no_poles dv (cK.of_isClosed_subset isClosed_closure sK) av
  have i1 (p) (hp : p ∈ S) := one_pole (hR p hp) (hgR p hp) (hcR p hp)
  have dec : (fun z => dbar χ z * g z) = fun z => dbar v z * g z +
      ∑ p ∈ S, χ p * (dbar (θ p (R p)) z * g z) := by
    funext z
    have dθ (p : ℂ) : DifferentiableAt ℝ (θ p (R p)) z := θ_diff.differentiable (by simp) z
    have e : χ = fun z => v z + ∑ p ∈ S, χ p * θ p (R p) z := by funext z; simp [v]
    have : dbar χ z = dbar v z + ∑ p ∈ S, χ p * dbar (θ p (R p)) z := by
      conv_lhs => rw [e]
      rw [dbar_add (dv.differentiable (by simp) z)
        (DifferentiableAt.fun_sum fun p _ => (dθ p).const_mul _),
        dbar_sum S fun p _ => (dθ p).const_mul _]
      simp only [dbar_smul (dθ _)]
    rw [this, add_mul, Finset.sum_mul]
    simp only [mul_assoc]
  have i2 : ∀ p ∈ S, Integrable fun z => χ p * (dbar (θ p (R p)) z * g z) :=
    fun p hp => (i1 p hp).1.const_mul _
  rw [dec]
  refine ⟨i0.add (integrable_finsetSum _ i2), ?_⟩
  rw [integral_add i0 (integrable_finsetSum _ i2), e0, zero_add, integral_finsetSum _ i2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [integral_const_mul, (i1 p hp).2]; ring

end Arche.Lessons.RiemannSurfaces.ResiduesPlane

import Arche.Lessons.GeoRiemannRoch.Integral

/-! The forms `d*du` and `du ∧ *dv` on a compact Riemann surface and the integration by parts
`∫ v d*du = -∫ dv ∧ *du` (`geo.riemann-roch.forms`, used throughout
`geo.riemann-roch.poisson.proof`). -/

open MeasureTheory Set Topology Filter Complex Laplacian InnerProductSpace
open scoped ContDiff Manifold ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Energy
open Shared Integral

section plane
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma comp_D {U : ℂ → F} {τ : ℂ → ℂ} {z a : ℂ} (hU : DifferentiableAt ℝ U (τ z))
    (hτ : HasDerivAt τ a z) (v : ℂ) : fderiv ℝ (U ∘ τ) z v = fderiv ℝ U (τ z) (a * v) := by
  have h := hU.hasFDerivAt.comp z (hτ.hasFDerivAt.restrictScalars ℝ)
  rw [h.fderiv]; simp [mul_comm]

lemma split (L : ℂ →L[ℝ] F) (v : ℂ) : L v = v.re • L 1 + v.im • L I := by
  conv_lhs => rw [show v = v.re • (1:ℂ) + v.im • I by simp]
  rw [map_add, map_smul, map_smul]

/-- The Laplacian in another holomorphic coordinate. -/
lemma comp_lap {U : ℂ → F} {τ : ℂ → ℂ} {z : ℂ} (hU : ContDiffAt ℝ ∞ U (τ z))
    (hτ : AnalyticAt ℂ τ z) : (Δ (U ∘ τ)) z = ‖deriv τ z‖^2 • (Δ U) (τ z) := by
  have d2 : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) (τ z)) (τ z) :=
    ((hU.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have cτ : HasDerivAt τ (deriv τ z) z := hτ.differentiableAt.hasDerivAt
  have cτ' : HasDerivAt (deriv τ) (deriv (deriv τ) z) z := hτ.deriv.differentiableAt.hasDerivAt
  have ev : ∀ v, (fun y => fderiv ℝ (U ∘ τ) y v) =ᶠ[𝓝 z]
      fun y => fderiv ℝ U (τ y) (deriv τ y * v) := by
    intro v
    have h1 : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ 1 U (τ y) :=
      cτ.continuousAt.eventually ((hU.of_le (m := 1) (by simp)).eventually (by simp))
    filter_upwards [h1, hτ.eventually_analyticAt] with y hy ay
    exact comp_D (hy.differentiableAt one_ne_zero) ay.differentiableAt.hasDerivAt v
  let B := fderiv ℝ (fderiv ℝ U) (τ z)
  let a := deriv τ z
  have second : ∀ v, fderiv ℝ (fun y => fderiv ℝ (U ∘ τ) y v) z v
      = B (a * v) (a * v) + fderiv ℝ U (τ z) (deriv (deriv τ) z * v * v) := by
    intro v
    rw [(ev v).fderiv_eq]
    have p1 := d2.comp z (cτ.hasFDerivAt.restrictScalars ℝ)
    have p2 := (cτ'.mul_const v).hasFDerivAt.restrictScalars ℝ
    have := p1.clm_apply p2
    rw [show (fun y => fderiv ℝ U (τ y) (deriv τ y * v))
      = fun y => (fderiv ℝ U ∘ τ) y (deriv τ y * v) from rfl, this.fderiv]
    simp [B, a, mul_comm, add_comm]
  have expr : ∀ {V : ℂ → F} {w : ℂ}, ContDiffAt ℝ ∞ V w → (Δ V) w =
      fderiv ℝ (fun y => fderiv ℝ V y 1) w 1 + fderiv ℝ (fun y => fderiv ℝ V y I) w I := by
    intro V w hV
    have hd : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) w) w :=
      ((hV.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
    have ap : ∀ v : ℂ, HasFDerivAt (fun z => fderiv ℝ V z v)
        ((ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ V) w)) w := fun v =>
      ((ContinuousLinearMap.apply ℝ F v).hasFDerivAt).comp w hd
    rw [laplacian_eq_iteratedFDeriv_complexPlane, (ap 1).fderiv, (ap I).fderiv]
    simp [iteratedFDeriv_two_apply]
  have hcomp : ContDiffAt ℝ ∞ (U ∘ τ) z :=
    hU.comp z ((hτ.contDiffAt (n := ∞)).restrict_scalars ℝ)
  rw [expr hcomp, second 1, second I]
  have cancel : deriv (deriv τ) z * I * I = -(deriv (deriv τ) z * 1 * 1) := by
    rw [mul_assoc, I_mul_I]; ring
  rw [cancel, map_neg, laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change _ = ‖a‖^2 • (B 1 1 + B I I)
  have e1 : ∀ v w : ℂ, B v w = (v.re * w.re) • B 1 1 + (v.re * w.im) • B 1 I
      + (v.im * w.re) • B I 1 + (v.im * w.im) • B I I := by
    intro v w
    have := split B v
    rw [this, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, split (B 1) w,
      split (B I) w]
    module
  rw [e1 (a*1), e1 (a*I), ← normSq_eq_norm_sq, normSq_apply]
  simp only [mul_one, mul_re, mul_im, I_re, I_im, mul_zero, zero_sub, add_zero]
  module

lemma smooth_lap {U : ℂ → F} {z : ℂ} (hU : ContDiffAt ℝ ∞ U z) : ContDiffAt ℝ ∞ (Δ U) z := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  have h : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ 2 U) z := hU.iteratedFDeriv_right (by simp)
  have ap : ∀ m : Fin 2 → ℂ, ContDiffAt ℝ ∞ (fun x => iteratedFDeriv ℝ 2 U x m) z := fun m =>
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) F m).contDiff.contDiffAt.comp z h
  exact (ap _).add (ap _)

/-- Integration by parts in the plane against a function with compact support in `Ω`. -/
lemma parts {W V : ℂ → ℝ} {Ω : Set ℂ} (ho : IsOpen Ω) (hW : ContDiff ℝ ∞ W)
    (cW : HasCompactSupport W) (tW : tsupport W ⊆ Ω) (hV : ContDiffOn ℝ ∞ V Ω) :
    ∫ z in Ω, W z * (Δ V) z = - ∫ z in Ω, (fderiv ℝ W z 1 * fderiv ℝ V z 1
      + fderiv ℝ W z I * fderiv ℝ V z I) := by
  have aV : ∀ z ∈ Ω, ContDiffAt ℝ ∞ V z := fun z hz => hV.contDiffAt (ho.mem_nhds hz)
  have dV : ∀ z ∈ Ω, ∀ v, ContDiffAt ℝ ∞ (fun y => fderiv ℝ V y v) z := fun z hz v =>
    ((aV z hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  let P : ℂ → ℂ → ℝ := fun v z => W z * fderiv ℝ V z v
  have sP : ∀ v, ContDiff ℝ ∞ (P v) := fun v => by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases h : z ∈ Ω
    · exact hW.contDiffAt.mul (dV z h v)
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h' => h (tW h')] with y hy
      simp [P, hy]
  have cP : ∀ v, HasCompactSupport (P v) := fun v => cW.mul_right
  have zero : ∀ v, ∫ z, fderiv ℝ (P v) z v = 0 := fun v => by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
      (f := fun _ => (1:ℝ)) (g := P v) (v := v) (by simp)
      (by simpa using (((sP v).continuous_fderiv (by simp)).clm_apply continuous_const
        |>.integrable_of_hasCompactSupport (((cP v).fderiv ℝ).comp_left
          (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp))))
      (by simpa using (sP v).continuous.integrable_of_hasCompactSupport (cP v))
      (fun x _ => by fun_prop) (fun x _ => (sP v).differentiable (by simp) x)
    simpa using this
  have int : ∀ v, Integrable fun z => fderiv ℝ (P v) z v := fun v =>
    (((sP v).continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (((cP v).fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp))
  have off : ∀ v, ∀ z ∉ Ω, fderiv ℝ (P v) z v = 0 := fun v z hz => by
    have : P v =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h' => hz (tW h')] with y hy
      simp [P, hy]
    rw [this.fderiv_eq]; simp
  have val : ∀ z ∈ Ω, ∀ v, fderiv ℝ (P v) z v = fderiv ℝ W z v * fderiv ℝ V z v
      + W z * fderiv ℝ (fun y => fderiv ℝ V y v) z v := fun z hz v => by
    have h := (hW.differentiable (by simp) z).hasFDerivAt.mul
      ((dV z hz v).differentiableAt (by simp)).hasFDerivAt
    rw [show P v = W * fun z => fderiv ℝ V z v from rfl, h.fderiv]; simp; ring
  have total : ∫ z in Ω, (fderiv ℝ (P 1) z 1 + fderiv ℝ (P I) z I) = 0 := by
    rw [integral_add (int 1).integrableOn (int I).integrableOn,
      setIntegral_eq_integral_of_forall_compl_eq_zero (off 1),
      setIntegral_eq_integral_of_forall_compl_eq_zero (off I), zero, zero, add_zero]
  have cD : ∀ v, Continuous fun z => fderiv ℝ W z v := fun v =>
    (hW.continuous_fderiv (by simp)).clm_apply continuous_const
  have ig : IntegrableOn (fun z => fderiv ℝ W z 1 * fderiv ℝ V z 1
      + fderiv ℝ W z I * fderiv ℝ V z I) Ω := by
    have h1 : ∀ v, IntegrableOn (fun z => fderiv ℝ W z v * fderiv ℝ V z v) Ω := fun v => by
      have cS : HasCompactSupport fun z => fderiv ℝ W z v :=
        (cW.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp)
      have c : Continuous fun z => fderiv ℝ W z v * fderiv ℝ V z v := by
        rw [continuous_iff_continuousAt]; intro z
        by_cases h : z ∈ Ω
        · exact (cD v).continuousAt.mul (dV z h v).continuousAt
        · refine (continuousAt_const (y := (0:ℝ))).congr ?_
          have : W =ᶠ[𝓝 z] fun _ => 0 :=
            notMem_tsupport_iff_eventuallyEq.1 fun h' => h (tW h')
          filter_upwards [this.eventuallyEq_nhds] with y hy
          rw [hy.fderiv_eq]; simp
      exact (c.integrable_of_hasCompactSupport cS.mul_right).integrableOn
    exact (h1 1).add (h1 I)
  have eq : ∀ z ∈ Ω, W z * (Δ V) z = (fderiv ℝ (P 1) z 1 + fderiv ℝ (P I) z I)
      - (fderiv ℝ W z 1 * fderiv ℝ V z 1 + fderiv ℝ W z I * fderiv ℝ V z I) := fun z hz => by
    have hd : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) z) z :=
      (((aV z hz).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
    have ap : ∀ v : ℂ, HasFDerivAt (fun z => fderiv ℝ V z v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ V) z)) z := fun v =>
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp z hd
    rw [val z hz, val z hz, laplacian_eq_iteratedFDeriv_complexPlane, (ap 1).fderiv, (ap I).fderiv]
    simp [iteratedFDeriv_two_apply]; ring
  rw [setIntegral_congr_fun ho.measurableSet eq,
    integral_sub (by exact (int 1).integrableOn.add (int I).integrableOn) ig, total, zero_sub]
end plane

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma local_eq {u : X → F} {e e' : Chart X} {z : ℂ} (hz : z ∈ ov e e') :
    u ∘ e.1.symm =ᶠ[𝓝 z] (u ∘ e'.1.symm) ∘ tr e e' := by
  filter_upwards [(ov_open e e').mem_nhds hz] with y hy
  simp only [Function.comp, tr_symm hy]

/-- The form `d*du = (u_xx + u_yy) dx ∧ dy`. -/
def lapF (u : X → F) (hu : Smooth u) : Form2 X F where
  den e := Δ (u ∘ e.1.symm)
  smooth e z hz := (smooth_lap (hu.at e hz)).contDiffWithinAt
  change e e' z hz := by
    rw [(laplacian_congr_nhds (local_eq (u := u) hz)).eq_of_nhds]
    exact comp_lap (hu.at e' (mem_ov.1 (tr_maps hz)).1) (tr_analytic e e' z hz)

/-- The form `du ∧ *dv = (u_x v_x + u_y v_y) dx ∧ dy`. -/
def gradF (u v : X → ℝ) (hu : Smooth u) (hv : Smooth v) : Form2 X ℝ where
  den e z := fderiv ℝ (u ∘ e.1.symm) z 1 * fderiv ℝ (v ∘ e.1.symm) z 1
    + fderiv ℝ (u ∘ e.1.symm) z I * fderiv ℝ (v ∘ e.1.symm) z I
  smooth e z hz := by
    have h : ∀ {w : X → ℝ}, Smooth w → ∀ d : ℂ,
        ContDiffAt ℝ ∞ (fun y => fderiv ℝ (w ∘ e.1.symm) y d) z := fun hw d =>
      ((hw.at e hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact (((h hu 1).mul (h hv 1)).add ((h hu I).mul (h hv I))).contDiffWithinAt
  change e e' z hz := by
    have h : ∀ {w : X → ℝ}, Smooth w → ∀ d : ℂ, fderiv ℝ (w ∘ e.1.symm) z d =
        fderiv ℝ (w ∘ e'.1.symm) (tr e e' z) (deriv (tr e e') z * d) := fun {w} hw d => by
      rw [(local_eq (u := w) hz).fderiv_eq]
      exact comp_D ((hw.at e' (mem_ov.1 (tr_maps hz)).1).differentiableAt (by simp)) (tr_deriv hz) d
    rw [h hu, h hu, h hv, h hv]
    generalize deriv (tr e e') z = a
    rw [split _ (a * 1), split _ (a * I), split (fderiv ℝ (v ∘ e'.1.symm) _) (a * 1),
      split (fderiv ℝ (v ∘ e'.1.symm) _) (a * I), ← normSq_eq_norm_sq, normSq_apply]
    simp only [mul_one, mul_re, mul_im, I_re, I_im, mul_zero, zero_sub, add_zero, smul_eq_mul]
    ring

lemma Smooth.mul {u v : X → ℝ} (hu : Smooth u) (hv : Smooth v) : Smooth fun x => u x * v x :=
  fun e => (hu e).mul (hv e)

lemma Smooth.add {u v : X → F} (hu : Smooth u) (hv : Smooth v) : Smooth fun x => u x + v x :=
  fun e => (hu e).add (hv e)

lemma smooth_const (a : F) : Smooth fun _ : X => a := fun _ => contDiffOn_const

variable [T2Space X] [CompactSpace X]

/-- A function that lives in one chart, read in the plane. -/
lemma to_plane {w : X → ℝ} (hw : Smooth w) (e : Chart X) (tw : tsupport w ⊆ e.1.source) :
    ContDiff ℝ ∞ (e.1.target.indicator (w ∘ e.1.symm)) ∧
    HasCompactSupport (e.1.target.indicator (w ∘ e.1.symm)) ∧
    tsupport (e.1.target.indicator (w ∘ e.1.symm)) ⊆ e.1.target := by
  let W := e.1.target.indicator (w ∘ e.1.symm)
  let K := e.1 '' tsupport w
  have cK : IsCompact K := ((isClosed_tsupport _).isCompact).image_of_continuousOn
    (e.1.continuousOn.mono tw)
  have KT : K ⊆ e.1.target := by rintro _ ⟨x, hx, rfl⟩; exact e.1.map_source (tw hx)
  have z : ∀ y ∉ K, W y = 0 := by
    intro y hy
    by_cases h : y ∈ e.1.target
    · simp only [W, indicator_of_mem h]
      exact image_eq_zero_of_notMem_tsupport (f := w) fun h' => hy ⟨_, h', e.1.right_inv h⟩
    · exact indicator_of_notMem h _
  have tK : tsupport W ⊆ K := closure_minimal (fun y hy => by
    by_contra h; exact hy (z y h)) cK.isClosed
  refine ⟨?_, HasCompactSupport.intro cK z, tK.trans KT⟩
  rw [contDiff_iff_contDiffAt]; intro y
  by_cases h : y ∈ e.1.target
  · refine (hw.at e h).congr_of_eventuallyEq ?_
    filter_upwards [e.1.open_target.mem_nhds h] with t ht using indicator_of_mem ht _
  · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.1 fun h' => h (KT (tK h')))

/-- A function in the plane that lives in the image of a chart, carried to the surface. -/
lemma to_surface {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (cφ : HasCompactSupport φ) (e : Chart X)
    (tφ : tsupport φ ⊆ e.1.target) : Smooth (e.1.source.indicator (φ ∘ e.1)) ∧
      tsupport (e.1.source.indicator (φ ∘ e.1)) ⊆ e.1.source := by
  let w := e.1.source.indicator (φ ∘ e.1)
  let K := e.1.symm '' tsupport φ
  have cK : IsCompact K := IsCompact.image_of_continuousOn cφ (e.1.continuousOn_symm.mono tφ)
  have KS : K ⊆ e.1.source := by rintro _ ⟨y, hy, rfl⟩; exact e.1.map_target (tφ hy)
  have z : ∀ x ∉ K, w x = 0 := by
    intro x hx
    by_cases h : x ∈ e.1.source
    · simp only [w, indicator_of_mem h]
      exact image_eq_zero_of_notMem_tsupport (f := φ) fun h' => hx ⟨_, h', e.1.left_inv h⟩
    · exact indicator_of_notMem h _
  have tK : tsupport w ⊆ K := closure_minimal (fun y hy => by
    by_contra h; exact hy (z y h)) cK.isClosed
  refine ⟨fun e' y hy => ContDiffAt.contDiffWithinAt ?_, tK.trans KS⟩
  by_cases h : e'.1.symm y ∈ e.1.source
  · have o : y ∈ ov e' e := mem_ov.2 ⟨hy, h⟩
    have s : ContDiffAt ℝ ∞ (φ ∘ tr e' e) y :=
      hφ.contDiffAt.comp y ((tr_smooth e' e).contDiffAt ((ov_open _ _).mem_nhds o))
    refine s.congr_of_eventuallyEq ?_
    filter_upwards [(ov_open e' e).mem_nhds o] with t ht
    simp only [Function.comp, indicator_of_mem (mem_ov.1 ht).2]; rfl
  · have h1 : e'.1.symm y ∉ tsupport w := fun h' => h (KS (tK h'))
    exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      ((e'.1.continuousAt_symm hy).eventually (notMem_tsupport_iff_eventuallyEq.1 h1))

variable [MeasurableSpace X] [BorelSpace X] (c : Cutoff X)

/-- The coefficient of `du ∧ *dv` with respect to `σ`. -/
abbrev gr {u v : X → ℝ} (hu : Smooth u) (hv : Smooth v) : X → ℝ := quot c (gradF u v hu hv)
/-- The coefficient of `d*du` with respect to `σ`. -/
abbrev la {u : X → F} (hu : Smooth u) : X → F := quot c (lapF u hu)

lemma chart_of (x : X) : ∃ e : Chart X, ∃ z ∈ e.1.target, e.1.symm z = x :=
  ⟨⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩, chartAt ℂ x x,
    (chartAt ℂ x).map_source (mem_chart_source ℂ x), (chartAt ℂ x).left_inv (mem_chart_source ℂ x)⟩

/-- Two functions on the surface with the same coefficients in the charts are equal. -/
lemma cancel {e : Chart X} {z : ℂ} (hz : z ∈ e.1.target) {a b : F}
    (h : c.sden e z • a = c.sden e z • b) : a = b := by
  have := congrArg ((c.sden e z)⁻¹ • ·) h
  simpa [smul_smul, inv_mul_cancel₀ (c.sden_pos hz).ne'] using this

lemma gr_comm {u v : X → ℝ} (hu : Smooth u) (hv : Smooth v) : gr c hu hv = gr c hv hu := by
  unfold gr; congr 1; simp only [gradF, mul_comm]

lemma gr_nonneg {u : X → ℝ} (hu : Smooth u) (x : X) : 0 ≤ gr c hu hu x := by
  obtain ⟨e, z, hz, rfl⟩ := chart_of x
  have h0 : 0 ≤ c.sden e z * gr c hu hu (e.1.symm z) := by
    rw [← smul_eq_mul, ← quot_spec c (gradF u u hu hu) e hz]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  exact nonneg_of_mul_nonneg_right h0 (c.sden_pos hz)

/-- The energy form is linear in its first argument. -/
lemma gr_lin {u v w : X → ℝ} (hu : Smooth u) (hv : Smooth v) (hw : Smooth w) (a b : ℝ)
    (h : Smooth fun x => a * u x + b * v x) (x : X) :
    gr c h hw x = a * gr c hu hw x + b * gr c hv hw x := by
  obtain ⟨e, z, hz, rfl⟩ := chart_of x
  refine cancel c hz ?_
  have q := fun (u : X → ℝ) (hu : Smooth u) => quot_spec c (gradF u w hu hw) e hz
  simp only [smul_eq_mul] at q ⊢
  rw [← q _ h, mul_add, mul_left_comm, ← q _ hu, mul_left_comm, ← q _ hv]
  have d := ((hu.at e hz).differentiableAt (by simp)).hasFDerivAt.const_mul a |>.add
    (((hv.at e hz).differentiableAt (by simp)).hasFDerivAt.const_mul b)
  have d' : fderiv ℝ ((fun x => a * u x + b * v x) ∘ e.1.symm) z = _ := d.fderiv
  simp only [gradF, d']
  simp; ring

lemma gr_zero {u v : X → ℝ} (hu : Smooth u) (hv : Smooth v) {x : X} (h : x ∉ tsupport u) :
    gr c hu hv x = 0 := by
  obtain ⟨e, z, hz, rfl⟩ := chart_of x
  refine cancel c hz ?_
  rw [← quot_spec c _ e hz, smul_zero]
  have : u ∘ e.1.symm =ᶠ[𝓝 z] fun _ => 0 :=
    (e.1.continuousAt_symm hz).eventually (notMem_tsupport_iff_eventuallyEq.1 h)
  simp [gradF, this.fderiv_eq]

lemma gr_sum {ι : Type*} (s : Finset ι) {u : ι → X → ℝ} (hu : ∀ i, Smooth (u i)) {v : X → ℝ}
    (hv : Smooth v) (h : Smooth fun x => ∑ i ∈ s, u i x) (x : X) :
    gr c h hv x = ∑ i ∈ s, gr c (hu i) hv x := by
  obtain ⟨e, z, hz, rfl⟩ := chart_of x
  refine cancel c hz ?_
  rw [Finset.smul_sum, ← quot_spec c _ e hz]
  simp_rw [← quot_spec c _ e hz]
  have d := HasFDerivAt.fun_sum fun i (_ : i ∈ s) =>
    (((hu i).at e hz).differentiableAt (by simp)).hasFDerivAt
  have d' : fderiv ℝ ((fun x => ∑ i ∈ s, u i x) ∘ e.1.symm) z = _ := d.fderiv
  simp only [gradF, d']
  simp [Finset.sum_mul, Finset.sum_add_distrib]

/-- Integration by parts for a function that lives in one chart. -/
lemma green_chart {w v : X → ℝ} (hw : Smooth w) (hv : Smooth v) (e : Chart X)
    (tw : tsupport w ⊆ e.1.source) :
    ∫ x, w x * la c hv x ∂(μ c) = - ∫ x, gr c hw hv x ∂(μ c) := by
  obtain ⟨sW, cW, tW⟩ := to_plane hw e tw
  have P := parts e.1.open_target sW cW tW (hv e)
  have c1 : Continuous fun x => w x * la c hv x := hw.continuous.mul (quot_smooth c _).continuous
  rw [int_chart c e c1.aestronglyMeasurable
      (fun x hx => by rw [image_eq_zero_of_notMem_tsupport fun h => hx (tw h), zero_mul]),
    int_chart c e (quot_smooth c _).continuous.aestronglyMeasurable
      (fun x hx => gr_zero c hw hv fun h => hx (tw h))]
  calc _ = ∫ z in e.1.target, e.1.target.indicator (w ∘ e.1.symm) z * (Δ (v ∘ e.1.symm)) z := by
        refine setIntegral_congr_fun e.1.open_target.measurableSet fun z hz => ?_
        have q : (Δ (v ∘ e.1.symm)) z = _ := quot_spec c (lapF v hv) e hz
        rw [indicator_of_mem hz, q]
        simp only [smul_eq_mul, Function.comp]; ring
    _ = _ := by
        rw [P]; congr 1
        refine setIntegral_congr_fun e.1.open_target.measurableSet fun z hz => ?_
        have q := quot_spec c (gradF w v hw hv) e hz
        have ev : e.1.target.indicator (w ∘ e.1.symm) =ᶠ[𝓝 z] w ∘ e.1.symm := by
          filter_upwards [e.1.open_target.mem_nhds hz] with t ht using indicator_of_mem ht _
        rw [← q, ev.fderiv_eq]; rfl

/-- Integration by parts on the surface: `∫ w d*dv = -∫ dw ∧ *dv`. -/
theorem green {w v : X → ℝ} (hw : Smooth w) (hv : Smooth v) :
    ∫ x, w x * la c hv x ∂(μ c) = - ∫ x, gr c hw hv x ∂(μ c) := by
  have hi : ∀ i, Smooth fun x => c.χ i x * w x := fun i => Smooth.mul (c.smooth i) hw
  have e1 : (fun x => ∑ i, c.χ i x * w x) = w := by
    ext x; rw [← Finset.sum_mul, c.sum, one_mul]
  have hs : Smooth fun x => ∑ i, c.χ i x * w x := by rw [e1]; exact hw
  have e2 : gr c hw hv = fun x => ∑ i, gr c (hi i) hv x := by
    ext x; rw [← gr_sum c Finset.univ hi hv hs]; congr 1; simp only [e1]
  have e3 : ∀ x, w x * la c hv x = ∑ i, (c.χ i x * w x) * la c hv x := fun x => by
    rw [← Finset.sum_mul, ← Finset.sum_mul, c.sum, one_mul]
  simp_rw [e3, e2]
  have ii : ∀ i, Integrable (fun x => c.χ i x * w x * la c hv x) (μ c) := fun i => integrable c
      ((hi i).continuous.mul (quot_smooth c _).continuous)
  rw [integral_finsetSum _ fun i _ => ii i,
    integral_finsetSum _ fun i _ => integrable c (quot_smooth c _).continuous,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => green_chart c (hi i) hv (c.chart i)
    ((tsupport_mul_subset_left).trans (c.supp i))

end Arche.Lessons.GeoRiemannRoch.Energy

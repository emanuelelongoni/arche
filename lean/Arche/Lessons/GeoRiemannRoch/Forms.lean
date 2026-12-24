import Arche.Lessons.GeoRiemannRoch.Poisson

/-! Smooth forms of degree one on a compact Riemann surface, as in `geo.riemann-roch.forms`: in
each chart `α = a dz + b dz̄`. Their derivative, their product, and `∫ dα = 0`. -/

open MeasureTheory Set Topology Filter Complex
open scoped ContDiff Manifold ENNReal ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Forms
open Shared Integral Energy Potential

section plane

lemma dbar_eq {g h : ℂ → ℂ} {z : ℂ} (e : g =ᶠ[𝓝 z] h) : dbar g z = dbar h z := by
  simp only [dbar, e.fderiv_eq]
lemma dz_eq {g h : ℂ → ℂ} {z : ℂ} (e : g =ᶠ[𝓝 z] h) : dz g z = dz h z := by
  simp only [dz, e.fderiv_eq]

lemma dbar_comp {U τ : ℂ → ℂ} {z a : ℂ} (hU : DifferentiableAt ℝ U (τ z))
    (hτ : HasDerivAt τ a z) : dbar (U ∘ τ) z = conj a * dbar U (τ z) := by
  simp only [dbar, comp_D hU hτ]
  rw [Potential.split _ (a * 1), Potential.split _ (a * I)]
  apply Complex.ext <;> simp <;> ring

lemma dz_comp {U τ : ℂ → ℂ} {z a : ℂ} (hU : DifferentiableAt ℝ U (τ z))
    (hτ : HasDerivAt τ a z) : dz (U ∘ τ) z = a * dz U (τ z) := by
  simp only [dz, comp_D hU hτ]
  rw [Potential.split _ (a * 1), Potential.split _ (a * I)]
  apply Complex.ext <;> simp <;> ring

lemma dbar_mul {g h : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    dbar (fun y => g y * h y) z = dbar g z * h z + g z * dbar h z := by
  simp only [dbar, fderiv_fun_mul hg hh]; simp; ring

lemma dz_mul {g h : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℝ h z) :
    dz (fun y => g y * h y) z = dz g z * h z + g z * dz h z := by
  simp only [dz, fderiv_fun_mul hg hh]; simp; ring

lemma dbar_conj {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    dbar (fun y => conj (g y)) z = conj (dz g z) := by
  have h := (conjCLE.toContinuousLinearMap).hasFDerivAt.comp z hg.hasFDerivAt
  have e : fderiv ℝ (fun y => conj (g y)) z = conjCLE.toContinuousLinearMap.comp (fderiv ℝ g z) :=
    h.fderiv
  simp [dbar, dz, e, sub_eq_add_neg, map_ofNat]

/-- A smooth function is holomorphic exactly if `u_{z̄} = 0`. -/
lemma holo_iff {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    DifferentiableAt ℂ g z ↔ dbar g z = 0 := by
  constructor
  · intro h
    have e : fderiv ℝ g z = (fderiv ℂ g z).restrictScalars ℝ :=
      (h.hasFDerivAt.restrictScalars ℝ).fderiv
    have : fderiv ℂ g z I = I * fderiv ℂ g z 1 := by
      conv_lhs => rw [show I = I • (1:ℂ) by simp, map_smul, smul_eq_mul]
    simp only [dbar, e, ContinuousLinearMap.coe_restrictScalars', this]
    linear_combination (fderiv ℂ g z 1 / 2) * I_sq
  · intro h
    have e : fderiv ℝ g z I = I * fderiv ℝ g z 1 := by
      simp only [dbar] at h; linear_combination (-2 * I) * h + (fderiv ℝ g z I) * I_sq
    have : HasDerivAt g (fderiv ℝ g z 1) z := by
      rw [hasDerivAt_iff_hasFDerivAt]
      refine hasFDerivAt_of_restrictScalars ℝ hg.hasFDerivAt ?_
      ext v
      simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply]
      rw [Potential.split _ v, e]
      simp only [smul_eq_mul]
      linear_combination (-fderiv ℝ g z 1) * re_add_im v
    exact this.differentiableAt

lemma smooth_dbar {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ ∞ g z) : ContDiffAt ℝ ∞ (dbar g) z := by
  have h : ∀ v : ℂ, ContDiffAt ℝ ∞ (fun y => fderiv ℝ g y v) z := fun v =>
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact ((h 1).add (contDiffAt_const.mul (h I))).div_const 2

lemma smooth_dz {g : ℂ → ℂ} {z : ℂ} (hg : ContDiffAt ℝ ∞ g z) : ContDiffAt ℝ ∞ (dz g) z := by
  have h : ∀ v : ℂ, ContDiffAt ℝ ∞ (fun y => fderiv ℝ g y v) z := fun v =>
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  exact ((h 1).sub (contDiffAt_const.mul (h I))).div_const 2

/-- The integral of a derivative of a function with compact support is `0`. -/
lemma zero_int {P : ℂ → ℂ} (sP : ContDiff ℝ ∞ P) (cP : HasCompactSupport P) :
    (Integrable (dz P) ∧ ∫ z, dz P z = 0) ∧ Integrable (dbar P) ∧ ∫ z, dbar P z = 0 := by
  have int : ∀ v, Integrable fun z => fderiv ℝ P z v := fun v =>
    ((sP.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      ((cP.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) (by simp))
  have zero : ∀ v, ∫ z, fderiv ℝ P z v = 0 := fun v => by
    have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
      (f := fun _ => (1:ℂ)) (g := P) (v := v) (by simp) (by simpa using int v)
      (by simpa using sP.continuous.integrable_of_hasCompactSupport cP)
      (fun x _ => by fun_prop) (fun x _ => sP.differentiable (by simp) x)
    simpa using this
  refine ⟨⟨((int 1).sub ((int I).const_mul I)).div_const 2, ?_⟩,
    ((int 1).add ((int I).const_mul I)).div_const 2, ?_⟩
  · simp only [dz]
    rw [integral_div, integral_sub (int 1) ((int I).const_mul I), integral_const_mul, zero, zero]
    simp
  · simp only [dbar]
    rw [integral_div, integral_add (int 1) ((int I).const_mul I), integral_const_mul, zero, zero]
    simp
end plane

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A smooth form of degree one: `a dz + b dz̄` in each chart. A change of coordinates multiplies
`dz` by a function and `dz̄` by the conjugate function. -/
structure Form1 (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  a : Chart X → ℂ → ℂ
  b : Chart X → ℂ → ℂ
  sa : ∀ e, ContDiffOn ℝ ∞ (a e) e.1.target
  sb : ∀ e, ContDiffOn ℝ ∞ (b e) e.1.target
  ca : ∀ e e', ∀ z ∈ ov e e', a e z = deriv (tr e e') z * a e' (tr e e' z)
  cb : ∀ e e', ∀ z ∈ ov e e', b e z = conj (deriv (tr e e') z) * b e' (tr e e' z)

variable [IsManifold 𝓘(ℂ) 1 X]

lemma sq_conj (a : ℂ) : ((‖a‖^2 : ℝ) : ℂ) = a * conj a := by
  rw [mul_conj, normSq_eq_norm_sq]

namespace Form1

lemma aa (α : Form1 X) (e : Chart X) {z : ℂ} (hz : z ∈ e.1.target) : ContDiffAt ℝ ∞ (α.a e) z :=
  (α.sa e).contDiffAt (e.1.open_target.mem_nhds hz)
lemma ab (α : Form1 X) (e : Chart X) {z : ℂ} (hz : z ∈ e.1.target) : ContDiffAt ℝ ∞ (α.b e) z :=
  (α.sb e).contDiffAt (e.1.open_target.mem_nhds hz)

/-- `dα = (b_z - a_{z̄}) dz ∧ dz̄`, with `dz ∧ dz̄ = -2i dx ∧ dy`. -/
def d (α : Form1 X) : Form2 X ℂ where
  den e z := -2 * I * (dz (α.b e) z - dbar (α.a e) z)
  smooth e z hz := (contDiffAt_const.mul ((smooth_dz (α.ab e hz)).sub
    (smooth_dbar (α.aa e hz)))).contDiffWithinAt
  change e e' z hz := by
    have hz' := (mem_ov.1 (tr_maps hz)).1
    have dd : DifferentiableAt ℂ (deriv (tr e e')) z := (tr_analytic e e' z hz).deriv.differentiableAt
    have dr := dd.restrictScalars ℝ
    have dc : DifferentiableAt ℝ (fun y => conj (deriv (tr e e') y)) z :=
      conjCLE.toContinuousLinearMap.differentiableAt.comp z dr
    have Ua := (α.aa e' hz').differentiableAt (by simp)
    have Ub := (α.ab e' hz').differentiableAt (by simp)
    have dt := (tr_deriv hz).differentiableAt.restrictScalars ℝ
    have e1 : α.a e =ᶠ[𝓝 z] fun y => deriv (tr e e') y * (α.a e' ∘ tr e e') y := by
      filter_upwards [(ov_open e e').mem_nhds hz] with y hy using α.ca e e' y hy
    have e2 : α.b e =ᶠ[𝓝 z] fun y => conj (deriv (tr e e') y) * (α.b e' ∘ tr e e') y := by
      filter_upwards [(ov_open e e').mem_nhds hz] with y hy using α.cb e e' y hy
    rw [dbar_eq e1, dz_eq e2, dbar_mul dr (Ua.comp z dt), dz_mul dc (Ub.comp z dt),
      dbar_comp Ua (tr_deriv hz), dz_comp Ub (tr_deriv hz), (holo_iff dr).1 dd,
      dz_conj dr, (holo_iff dr).1 dd, real_smul, sq_conj]
    simp; ring

/-- `(a dz + b dz̄) ∧ (a' dz + b' dz̄) = (a b' - b a') dz ∧ dz̄`. -/
def wedge (α β : Form1 X) : Form2 X ℂ where
  den e z := -2 * I * (α.a e z * β.b e z - α.b e z * β.a e z)
  smooth e := contDiffOn_const.mul (((α.sa e).mul (β.sb e)).sub ((α.sb e).mul (β.sa e)))
  change e e' z hz := by
    rw [α.ca e e' z hz, α.cb e e' z hz, β.ca e e' z hz, β.cb e e' z hz, real_smul, sq_conj]; ring

/-- The conjugate form. -/
def bar (α : Form1 X) : Form1 X where
  a e z := conj (α.b e z)
  b e z := conj (α.a e z)
  sa e := conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (α.sb e)
  sb e := conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (α.sa e)
  ca e e' z hz := by rw [α.cb e e' z hz]; simp
  cb e e' z hz := by rw [α.ca e e' z hz]; simp

/-- `f α` for a smooth function `f`. -/
def mul (f : X → ℂ) (hf : Smooth f) (α : Form1 X) : Form1 X where
  a e z := f (e.1.symm z) * α.a e z
  b e z := f (e.1.symm z) * α.b e z
  sa e := (hf e).mul (α.sa e)
  sb e := (hf e).mul (α.sb e)
  ca e e' z hz := by rw [α.ca e e' z hz, tr_symm hz]; ring
  cb e e' z hz := by rw [α.cb e e' z hz, tr_symm hz]; ring

/-- `du = u_z dz + u_{z̄} dz̄`. -/
def diff (u : X → ℂ) (hu : Smooth u) : Form1 X where
  a e := dz (u ∘ e.1.symm)
  b e := dbar (u ∘ e.1.symm)
  sa e z hz := (smooth_dz (hu.at e hz)).contDiffWithinAt
  sb e z hz := (smooth_dbar (hu.at e hz)).contDiffWithinAt
  ca e e' z hz := by
    rw [dz_eq (local_eq (u := u) hz), dz_comp ((hu.at e' (mem_ov.1 (tr_maps hz)).1).differentiableAt
      (by simp)) (tr_deriv hz)]
  cb e e' z hz := by
    rw [dbar_eq (local_eq (u := u) hz), dbar_comp ((hu.at e'
      (mem_ov.1 (tr_maps hz)).1).differentiableAt (by simp)) (tr_deriv hz)]

/-- The part of type `(1,0)`. -/
def left (α : Form1 X) : Form1 X where
  a := α.a
  b _ _ := 0
  sa := α.sa
  sb _ := contDiffOn_const
  ca := α.ca
  cb _ _ _ _ := by simp

/-- The part of type `(0,1)`. -/
def right (α : Form1 X) : Form1 X where
  a _ _ := 0
  b := α.b
  sa _ := contDiffOn_const
  sb := α.sb
  ca _ _ _ _ := by simp
  cb := α.cb

instance : Sub (Form1 X) := ⟨fun α β =>
  { a := fun e z => α.a e z - β.a e z
    b := fun e z => α.b e z - β.b e z
    sa := fun e => (α.sa e).sub (β.sa e)
    sb := fun e => (α.sb e).sub (β.sb e)
    ca := fun e e' z hz => by rw [α.ca e e' z hz, β.ca e e' z hz]; ring
    cb := fun e e' z hz => by rw [α.cb e e' z hz, β.cb e e' z hz]; ring }⟩

@[simp] lemma sub_a (α β : Form1 X) (e z) : (α - β).a e z = α.a e z - β.a e z := rfl
@[simp] lemma sub_b (α β : Form1 X) (e z) : (α - β).b e z = α.b e z - β.b e z := rfl

end Form1

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] (c : Cutoff X)

lemma csmooth (i : c.ι) : Smooth fun x => (c.χ i x : ℂ) :=
  Poisson.smooth_map ofRealCLM (c.smooth i)

/-- One piece of the integral of `dα`: the derivative of a function with compact support. -/
lemma piece (α : Form1 X) (i : c.ι) :
    ∫ x, quot c (α.mul _ (csmooth c i)).d x ∂(μ c) = 0 := by
  let e := c.chart i
  let β := α.mul _ (csmooth c i)
  obtain ⟨sW, cW, tW⟩ := to_plane (c.smooth i) e (c.supp i)
  let W := e.1.target.indicator (c.χ i ∘ e.1.symm)
  have pl : ∀ p : ℂ → ℂ, ContDiffOn ℝ ∞ p e.1.target →
      ContDiff ℝ ∞ (fun z => (W z : ℂ) * p z) ∧ HasCompactSupport (fun z => (W z : ℂ) * p z) := by
    intro p hp
    constructor
    · rw [contDiff_iff_contDiffAt]; intro z
      by_cases h : z ∈ e.1.target
      · exact (ofRealCLM.contDiff.comp sW).contDiffAt.mul (hp.contDiffAt (e.1.open_target.mem_nhds h))
      · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h' => h (tW h')] with y hy
        have : W y = 0 := hy
        simp [this]
    · exact (cW.comp_left (g := fun t : ℝ => (t:ℂ)) (by simp)).mul_right
  obtain ⟨sa, ka⟩ := pl _ (α.sa e)
  obtain ⟨sb, kb⟩ := pl _ (α.sb e)
  have off : ∀ x ∉ e.1.source, quot c β.d x = 0 := fun x hx => by
    obtain ⟨e', z, hz, rfl⟩ := chart_of x
    refine cancel c hz ?_
    rw [← quot_spec c _ e' hz, smul_zero]
    have h0 : ∀ᶠ y in 𝓝 z, c.χ i (e'.1.symm y) = 0 := (e'.1.continuousAt_symm hz).eventually
      (notMem_tsupport_iff_eventuallyEq.1 fun h => hx (c.supp i h))
    have h1 : β.a e' =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [h0] with y hy; simp [β, Form1.mul, hy]
    have h2 : β.b e' =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [h0] with y hy; simp [β, Form1.mul, hy]
    simp only [Form1.d, dz_eq h2, dbar_eq h1]; simp [dz, dbar]
  rw [int_chart c e (quot_smooth c _).continuous.aestronglyMeasurable off]
  let G := fun z => -2 * I * (dz (fun z => (W z : ℂ) * α.b e z) z
    - dbar (fun z => (W z : ℂ) * α.a e z) z)
  have eq : ∀ z ∈ e.1.target, c.sden e z • quot c β.d (e.1.symm z) = G z := fun z hz => by
    rw [← quot_spec c _ e hz]
    have near := e.1.open_target.mem_nhds hz
    have h1 : β.a e =ᶠ[𝓝 z] fun z => (W z : ℂ) * α.a e z := by
      filter_upwards [near] with y hy; simp [β, Form1.mul, W, indicator_of_mem hy]
    have h2 : β.b e =ᶠ[𝓝 z] fun z => (W z : ℂ) * α.b e z := by
      filter_upwards [near] with y hy; simp [β, Form1.mul, W, indicator_of_mem hy]
    simp only [Form1.d, dz_eq h2, dbar_eq h1, G]
  rw [setIntegral_congr_fun e.1.open_target.measurableSet eq,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · obtain ⟨⟨i1, z1⟩, -⟩ := zero_int sb kb
    obtain ⟨-, i2, z2⟩ := zero_int sa ka
    simp only [G]
    rw [integral_const_mul, integral_sub i1 i2, z1, z2]; simp
  · intro z hz
    have h0 : ∀ᶠ y in 𝓝 z, W y = 0 := notMem_tsupport_iff_eventuallyEq.1 fun h' => hz (tW h')
    have h1 : (fun z => (W z : ℂ) * α.a e z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [h0] with y hy; simp [hy]
    have h2 : (fun z => (W z : ℂ) * α.b e z) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [h0] with y hy; simp [hy]
    simp only [G, dz_eq h2, dbar_eq h1]; simp [dz, dbar]

/-- `∫ dα = 0` for every smooth form of degree one. -/
theorem stokes (α : Form1 X) : c.integral α.d = 0 := by
  rw [Integral.integral_eq]
  have e : ∀ x, quot c α.d x = ∑ i, quot c (α.mul _ (csmooth c i)).d x := fun x => by
    obtain ⟨e, z, hz, rfl⟩ := chart_of x
    refine cancel c hz ?_
    rw [Finset.smul_sum, ← quot_spec c _ e hz]
    simp_rw [← quot_spec c _ e hz]
    have s : ∀ p : ℂ → ℂ, (fun y => p y) =
        fun y => ∑ i, (c.χ i (e.1.symm y) : ℂ) * p y := fun p => by
      ext y; rw [← Finset.sum_mul, ← ofReal_sum, c.sum, ofReal_one, one_mul]
    have D : ∀ p : ℂ → ℂ, ContDiffAt ℝ ∞ p z → fderiv ℝ p z =
        ∑ i, fderiv ℝ (fun y => (c.χ i (e.1.symm y) : ℂ) * p y) z := fun p hp => by
      conv_lhs => rw [show p = _ from s p]
      exact (HasFDerivAt.fun_sum fun i _ => (((csmooth c i).at e hz).mul hp).differentiableAt
        (by simp) |>.hasFDerivAt).fderiv
    simp only [Form1.d, Form1.mul, dz, dbar]
    rw [D _ (α.aa e hz), D _ (α.ab e hz)]
    simp only [_root_.sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, Finset.sum_div]
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable c (quot_smooth c _).continuous]
  exact Finset.sum_eq_zero fun i _ => piece c α i

/-- The integral over a part of a chart. -/
lemma int_part {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    (ρ : Form2 X F) (e : Chart X) {B : Set ℂ} (hB : MeasurableSet (e.1.symm '' B))
    (mB : MeasurableSet B) (sub : B ⊆ e.1.target) :
    ∫ x in e.1.symm '' B, quot c ρ x ∂(μ c) = ∫ z in B, ρ.den e z := by
  have h0 : ∀ x ∉ e.1.source, (e.1.symm '' B).indicator (quot c ρ) x = 0 := fun x hx =>
    indicator_of_notMem (by rintro ⟨y, hy, rfl⟩; exact hx (e.1.map_target (sub hy))) _
  rw [← integral_indicator hB, int_chart c e
    ((quot_smooth c _).continuous.aestronglyMeasurable.indicator hB) h0]
  have eq : ∀ z ∈ e.1.target, c.sden e z • (e.1.symm '' B).indicator (quot c ρ) (e.1.symm z)
      = B.indicator (ρ.den e) z := fun z hz => by
    by_cases h : z ∈ B
    · rw [indicator_of_mem h, indicator_of_mem (mem_image_of_mem _ h), ← quot_spec c _ e hz]
    · rw [indicator_of_notMem h, indicator_of_notMem, smul_zero]
      rintro ⟨y, hy, h'⟩
      exact h (e.1.symm.injOn (sub hy) hz h' ▸ hy)
  rw [setIntegral_congr_fun e.1.open_target.measurableSet eq, setIntegral_indicator mB,
    inter_eq_self_of_subset_right sub]

end Arche.Lessons.GeoRiemannRoch.Forms

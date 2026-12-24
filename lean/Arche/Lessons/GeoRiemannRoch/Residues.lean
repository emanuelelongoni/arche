import Arche.Lessons.GeoRiemannRoch.Forms

/-! Residues of functions of one variable, and Step 1 of `geo.riemann-roch.principal-parts.proof`
in the plane: for a cutoff `χ` that depends only on `|z|`, the integral of `χ_z̄ a` is `-π Res a`. -/

open MeasureTheory Set Topology Filter Complex Metric
open scoped ContDiff Real ComplexConjugate
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Residues
open Potential Forms

/-- The residue: the value of `(1/2πi) ∮ a dz` over small circles around `p`. -/
def res (a : ℂ → ℂ) (p : ℂ) : ℂ :=
  limUnder (𝓝[>] (0:ℝ)) fun r => (2 * π * I)⁻¹ * ∮ z in C(p, r), a z

lemma res_of {a : ℂ → ℂ} {p v : ℂ} (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ∮ z in C(p, r), a z = v) :
    res a p = (2 * π * I)⁻¹ * v := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with r hr; rw [hr]

lemma two_pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]

/-- The integral over a circle does not depend on the radius. -/
lemma circle {a : ℂ → ℂ} {p : ℂ} {R : ℝ} (h : ∀ z ∈ closedBall p R, z ≠ p → DifferentiableAt ℂ a z)
    {r : ℝ} (hr : 0 < r) (hR : r ≤ R) : ∮ z in C(p, r), a z = 2 * π * I * res a p := by
  have ne : ∀ {z : ℂ} {s : ℝ}, 0 < s → z ∉ ball p s → z ≠ p := by
    rintro z s hs hz rfl; exact hz (mem_ball_self hs)
  have : res a p = (2 * π * I)⁻¹ * ∮ z in C(p, r), a z := by
    refine res_of ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    refine (circleIntegral_eq_of_differentiable_on_annulus_off_countable hs.1 hs.2.le
      countable_empty (fun z hz => ?_) fun z hz => ?_).symm
    · exact (h z (closedBall_subset_closedBall hR hz.1) (ne hs.1 hz.2)).continuousAt.continuousWithinAt
    · exact h z (closedBall_subset_closedBall hR (ball_subset_closedBall hz.1.1))
        (ne hs.1 fun h => hz.1.2 (ball_subset_closedBall h))
  rw [this, mul_inv_cancel_left₀ two_pi]

lemma eventually_circle {P : ℂ → Prop} {p : ℂ} (h : ∀ᶠ z in 𝓝[≠] p, P z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ sphere p r, P z := by
  obtain ⟨R, hR, H⟩ := (nhdsWithin_hasBasis nhds_basis_ball _).mem_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr z hz
  refine H ⟨?_, ?_⟩
  · rw [mem_ball, mem_sphere.1 hz]; exact hr.2
  · rintro rfl; simp at hz; exact hr.1.ne hz

lemma res_congr {a b : ℂ → ℂ} {p : ℂ} (h : a =ᶠ[𝓝[≠] p] b) : res a p = res b p := by
  unfold res limUnder
  congr 1
  refine Filter.map_congr ?_
  filter_upwards [eventually_circle h, self_mem_nhdsWithin] with r hr r0
  rw [circleIntegral.integral_congr (le_of_lt r0) hr]

lemma exists_disc {a : ℂ → ℂ} {p : ℂ} (h : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ a z) :
    ∃ R > 0, ∀ z ∈ closedBall p R, z ≠ p → DifferentiableAt ℂ a z := by
  obtain ⟨R, hR, H⟩ := (nhdsWithin_hasBasis nhds_basis_closedBall _).mem_iff.1 h
  exact ⟨R, hR, fun z hz hne => H ⟨hz, hne⟩⟩

lemma integrable_circle {a : ℂ → ℂ} {p : ℂ} (h : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ a z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), CircleIntegrable a p r := by
  filter_upwards [eventually_circle h, self_mem_nhdsWithin] with r hr r0
  exact ContinuousOn.circleIntegrable (le_of_lt r0) fun z hz =>
    (hr z hz).continuousAt.continuousWithinAt

lemma res_lin {a b : ℂ → ℂ} {p : ℂ} (ha : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ a z)
    (hb : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ b z) (s t : ℂ) :
    res (fun z => s * a z + t * b z) p = s * res a p + t * res b p := by
  obtain ⟨R, R0, hR⟩ := exists_disc ha
  obtain ⟨R', R0', hR'⟩ := exists_disc hb
  rw [res_of (v := s * (2 * π * I * res a p) + t * (2 * π * I * res b p))]
  · field_simp [two_pi]
  · filter_upwards [integrable_circle ha, integrable_circle hb, Ioo_mem_nhdsGT R0,
      Ioo_mem_nhdsGT R0'] with r ia ib h1 h2
    rw [← circle hR h1.1 h1.2.le, ← circle hR' h2.1 h2.2.le,
      circleIntegral.integral_add (f := fun z => s * a z) (g := fun z => t * b z)
        (ia.const_mul s) (ib.const_mul t),
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul]

lemma res_analytic {a : ℂ → ℂ} {p : ℂ} (h : AnalyticAt ℂ a p) : res a p = 0 := by
  obtain ⟨R, R0, hR⟩ := nhds_basis_closedBall.mem_iff.1
    (h.eventually_analyticAt)
  rw [res_of (v := 0), mul_zero]
  filter_upwards [Ioo_mem_nhdsGT R0] with r hr
  refine circleIntegral_eq_zero_of_differentiable_on_off_countable hr.1.le countable_empty
    (fun z hz => ?_) fun z hz => ?_
  · exact (hR (closedBall_subset_closedBall hr.2.le hz)).continuousAt.continuousWithinAt
  · exact (hR (closedBall_subset_closedBall hr.2.le (ball_subset_closedBall hz.1))).differentiableAt

lemma res_inv (p k : ℂ) : res (fun z => k * (z - p)⁻¹) p = k := by
  rw [res_of (v := k * (2 * π * I))]
  · field_simp [two_pi]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [circleIntegral.integral_const_mul, circleIntegral.integral_sub_center_inv _ (ne_of_gt hr)]

/-! ### The cutoff -/

def g (R t : ℝ) : ℝ := Real.smoothTransition ((R^2 - t) / (3 * R^2 / 4))

lemma g_smooth (R : ℝ) : ContDiff ℝ ∞ (g R) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)

/-- A cutoff that depends only on `|z - p|`: it is `1` for `|z - p| ≤ R/2` and `0` for
`|z - p| ≥ R`. -/
def cut (p : ℂ) (R : ℝ) (z : ℂ) : ℝ := g R (normSq (z - p))

lemma normSq_smooth : ContDiff ℝ ∞ (fun z : ℂ => normSq z) := by
  have : (fun z : ℂ => normSq z) = fun z => ‖z‖^2 := by ext z; rw [normSq_eq_norm_sq]
  rw [this]; exact contDiff_norm_sq ℝ

variable {p : ℂ} {R : ℝ}

lemma cut_smooth : ContDiff ℝ ∞ (cut p R) :=
  (g_smooth R).comp (normSq_smooth.comp (contDiff_id.sub contDiff_const))

lemma cut_one (R0 : 0 < R) {z : ℂ} (h : dist z p ≤ R / 2) : cut p R z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by positivity), normSq_eq_norm_sq, ← dist_eq_norm]
  nlinarith [dist_nonneg (x := z) (y := p)]

lemma g_zero (R0 : 0 < R) {t : ℝ} (h : R^2 ≤ t) : g R t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

lemma cut_zero (R0 : 0 < R) {z : ℂ} (h : R ≤ dist z p) : cut p R z = 0 := by
  refine g_zero R0 ?_
  rw [normSq_eq_norm_sq, ← dist_eq_norm]; nlinarith

lemma cut_supp (R0 : 0 < R) : tsupport (cut p R) ⊆ closedBall p R :=
  closure_minimal (fun z hz => by
    by_contra h
    exact hz (cut_zero R0 (not_le.1 h).le)) isClosed_closedBall

/-- `χ` with complex values. -/
def cutC (p : ℂ) (R : ℝ) (z : ℂ) : ℂ := cut p R z

lemma cutC_smooth : ContDiff ℝ ∞ (cutC p R) := ofRealCLM.contDiff.comp cut_smooth

lemma near_one (R0 : 0 < R) : cutC p R =ᶠ[𝓝 p] fun _ => 1 := by
  filter_upwards [closedBall_mem_nhds p (half_pos R0)] with z hz
  simp [cutC, cut_one R0 hz]

lemma dbar_cut (z : ℂ) : dbar (cutC p R) z = ((deriv (g R) (normSq (z - p)) : ℝ) : ℂ) * (z - p) := by
  have h1 : HasFDerivAt (fun z : ℂ => normSq (z - p))
      ((2 * (z - p).re) • reCLM + (2 * (z - p).im) • imCLM) z := by
    have a := (reCLM.hasFDerivAt (x := z)).sub_const p.re
    have b := (imCLM.hasFDerivAt (x := z)).sub_const p.im
    have := (a.mul a).add (b.mul b)
    refine (this.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [normSq_apply]
    · ext v; simp; ring
  have h2 : HasDerivAt (g R) (deriv (g R) (normSq (z - p))) (normSq (z - p)) :=
    ((g_smooth R).differentiable (by simp) _).hasDerivAt
  have h3 := (ofRealCLM.hasFDerivAt (x := cut p R z)).comp z (h2.comp_hasFDerivAt z h1)
  have h4 : fderiv ℝ (cutC p R) z = _ := h3.fderiv
  rw [dbar, h4]
  apply Complex.ext <;> simp <;> ring

lemma dbar_near (R0 : 0 < R) : dbar (cutC p R) =ᶠ[𝓝 p] fun _ => 0 := by
  filter_upwards [(near_one R0).eventuallyEq_nhds] with z hz
  rw [dbar_eq hz]; simp [dbar]

lemma dbar_far (R0 : 0 < R) {z : ℂ} (h : z ∉ closedBall p R) : dbar (cutC p R) z = 0 := by
  have : cutC p R =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
    simp [cutC, cut_zero R0 (not_le.1 hy).le]
  rw [dbar_eq this]; simp [dbar]

/-- `χ_z̄ a` is a smooth function with compact support. -/
lemma piece_smooth (R0 : 0 < R) {a : ℂ → ℂ} {U : Set ℂ} (oU : IsOpen U) (sub : closedBall p R ⊆ U)
    (h : ∀ z ∈ U, z ≠ p → DifferentiableAt ℂ a z) :
    ContDiff ℝ ∞ (fun z => dbar (cutC p R) z * a z) := by
  rw [contDiff_iff_contDiffAt]; intro z
  by_cases hp : z = p
  · subst hp
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [dbar_near R0] with y hy; simp [hy]
  by_cases hU : z ∈ U
  · have o : IsOpen (U \ {p}) := oU.sdiff isClosed_singleton
    have d : DifferentiableOn ℂ a (U \ {p}) := fun y hy => (h y hy.1 hy.2).differentiableWithinAt
    exact (smooth_dbar cutC_smooth.contDiffAt).mul
      ((((d.analyticOnNhd o) z ⟨hU, hp⟩).contDiffAt (n := ∞)).restrict_scalars ℝ)
  · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds fun h' => hU (sub h')] with y hy
    simp [dbar_far R0 hy]

/-- **Step 1** in the plane, in polar coordinates. -/
theorem step_one (R0 : 0 < R) {a : ℂ → ℂ} {U : Set ℂ} (oU : IsOpen U) (sub : closedBall p R ⊆ U)
    (h : ∀ z ∈ U, z ≠ p → DifferentiableAt ℂ a z) :
    ∫ z, dbar (cutC p R) z * a z = - π * res a p := by
  let F := fun z => dbar (cutC p R) z * a z
  have cF : Continuous F := (piece_smooth R0 oU sub h).continuous
  let H : ℝ × ℝ → ℂ := fun q => q.1 • F (p + q.1 * dir q.2)
  have cH : Continuous H := by
    have : Continuous fun q : ℝ × ℝ => p + (q.1:ℂ) * dir q.2 := by fun_prop
    exact continuous_fst.smul (cF.comp this)
  have dist' : ∀ (r θ : ℝ), 0 ≤ r → dist (p + r * dir θ) p = r := fun r θ hr => by
    have : ‖dir θ‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq, dir_sq]; simp
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, this, mul_one, norm_real,
      Real.norm_of_nonneg hr]
  have H0 : ∀ q : ℝ × ℝ, R < q.1 → H q = 0 := fun q hq => by
    have : p + q.1 * dir q.2 ∉ closedBall p R := by
      rw [mem_closedBall, dist' _ _ (R0.le.trans hq.le)]; exact not_le.2 hq
    simp [H, F, dbar_far R0 this]
  have int : IntegrableOn H (Ioi (0:ℝ) ×ˢ Ioo (-π) π) := by
    have i : IntegrableOn H (Icc 0 R ×ˢ Icc (-π) π) :=
      cH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine IntegrableOn.of_forall_sdiff_eq_zero i (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨r, θ⟩ ⟨⟨h1, h2⟩, h3⟩
    refine H0 _ ?_
    by_contra h
    exact h3 ⟨⟨le_of_lt h1, not_lt.1 h⟩, Ioo_subset_Icc_self h2⟩
  have e2 : ∫ z, F z = ∫ q in Ioi (0:ℝ) ×ˢ Ioo (-π) π, H q := by
    rw [← integral_add_left_eq_self F p, ← Complex.integral_comp_polarCoord_symm,
      show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q _ => ?_
    have e : Complex.polarCoord.symm q = q.1 * dir q.2 := by simp [dir]
    simp only [H, e]
  -- the inner integral
  have inner : ∀ r ∈ Ioi (0:ℝ), ∫ θ in Ioo (-π) π, H (r, θ)
      = (r * deriv (g R) (r^2) : ℝ) * (2 * π * res a p) := by
    intro r hr
    have hr : 0 < r := hr
    by_cases hR : r ≤ R
    · have ci := circle (fun z hz => h z (sub hz)) hr hR
      have per : Function.Periodic (fun θ => deriv (circleMap p r) θ • a (circleMap p r θ))
          (2 * π) := fun θ => by
        simp only [deriv_circleMap, periodic_circleMap p r θ, periodic_circleMap 0 r θ]
      have shift := per.intervalIntegral_add_eq (-π) 0
      rw [zero_add, show -π + 2 * π = π by ring] at shift
      rw [circleIntegral, ← shift, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo] at ci
      have eq : ∀ θ : ℝ, H (r, θ) = ((r * deriv (g R) (r^2) : ℝ) * I⁻¹ : ℂ) *
          (deriv (circleMap p r) θ • a (circleMap p r θ)) := fun θ => by
        have c1 : circleMap p r θ = p + r * dir θ := by simp [circleMap, dir, exp_mul_I]
        have c2 : circleMap 0 r θ = r * dir θ := by simp [circleMap, dir, exp_mul_I]
        have n : normSq (p + r * dir θ - p) = r^2 := by
          rw [normSq_eq_norm_sq, ← dist_eq_norm, dist' r θ hr.le]
        simp only [H, F, dbar_cut, n, deriv_circleMap, c1, c2, real_smul, smul_eq_mul]
        push_cast; field_simp; ring
      simp_rw [eq]
      rw [integral_const_mul, ci]; field_simp
    · have z : deriv (g R) (r^2) = 0 := by
        have : g R =ᶠ[𝓝 (r^2)] fun _ => 0 := by
          filter_upwards [lt_mem_nhds (show R^2 < r^2 by nlinarith)] with t ht
          exact g_zero R0 ht.le
        rw [this.deriv_eq]; simp
      have : ∀ θ, H (r, θ) = 0 := fun θ => H0 (r, θ) (not_le.1 hR)
      simp [this, z]
  -- the outer integral
  have outer : ∫ r in Ioi (0:ℝ), r * deriv (g R) (r^2) = -1/2 := by
    have z : ∀ r ∈ Ioi (0:ℝ) \ Ioc 0 R, r * deriv (g R) (r^2) = 0 := fun r hr => by
      have hr' : R < r := by
        by_contra k; exact hr.2 ⟨hr.1, not_lt.1 k⟩
      have : g R =ᶠ[𝓝 (r^2)] fun _ => 0 := by
        filter_upwards [lt_mem_nhds (show R^2 < r^2 by nlinarith)] with t ht
        exact g_zero R0 ht.le
      rw [this.deriv_eq]; simp
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ioc 0 R ⊆ Ioi 0 from fun r hr => hr.1) z, ← intervalIntegral.integral_of_le R0.le]
    have D : ∀ r ∈ uIcc 0 R, HasDerivAt (fun r => g R (r^2) / 2) (r * deriv (g R) (r^2)) r :=
      fun r _ => by
        have h2 := ((g_smooth R).differentiable (by simp) (r^2)).hasDerivAt
        have := (h2.comp r (hasDerivAt_pow 2 r)).div_const 2
        convert this using 1; simp; ring
    have cd : Continuous (deriv (g R)) := (g_smooth R).continuous_deriv (by simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D
      ((continuous_id.mul (cd.comp (continuous_pow 2))).intervalIntegrable _ _), g_zero R0 le_rfl]
    have : g R (0^2) = 1 := Real.smoothTransition.one_of_one_le (by
      rw [one_le_div (by positivity)]; nlinarith)
    rw [this]; norm_num
  change ∫ z, F z = _
  rw [e2, Measure.volume_eq_prod, setIntegral_prod _ (by exact int),
    setIntegral_congr_fun measurableSet_Ioi inner, integral_mul_const, integral_complex_ofReal, outer]
  push_cast; ring

end Arche.Lessons.GeoRiemannRoch.Residues

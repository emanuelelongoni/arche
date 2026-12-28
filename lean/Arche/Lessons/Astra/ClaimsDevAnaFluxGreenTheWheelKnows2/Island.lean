import Arche.Lessons.Forms.Green
set_option autoImplicit false

namespace Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows2.Island
noncomputable section

open Real MeasureTheory Set Metric Filter Topology
open Arche.Lessons.Forms.Homotopy Arche.Lessons.Forms.Green
open scoped ContDiff

-- Homotopy.slice and square, specialized to C¹ instead of C∞.
lemma sliceOne (A : S → ℝ) (ha : ∀ x ∈ D, ContDiffAt ℝ 1 A x)
    (p : ℝ → S) (v : S) (hp : MapsTo p J D) (hd : ∀ t, HasDerivAt p v t) :
    (∫ t in J, fderiv ℝ A (p t) v) = A (p 1) - A (p 0) := by
  have hc : ContinuousOn (fun t => fderiv ℝ A (p t) v) J := by
    intro t ht
    exact (((ha _ (hp ht)).fderiv_right (m := 0) (by simp)).continuousAt.comp
      (hd t).continuousAt |>.clm_apply continuousAt_const).continuousWithinAt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := A ∘ p)
  · rw [uIcc_of_le zero_le_one]
    exact fun t ht => ((ha _ (hp ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t)
  · exact hc.intervalIntegrable_of_Icc zero_le_one

lemma squareOne (A B : S → ℝ)
    (ha : ∀ x ∈ D, ContDiffAt ℝ 1 A x) (hb : ∀ x ∈ D, ContDiffAt ℝ 1 B x) :
    (∫ s in J, ∫ t in J, fderiv ℝ B (s,t) e) -
    (∫ s in J, ∫ t in J, fderiv ℝ A (s,t) b) =
    (edge B (1,·) - edge B (0,·)) - (edge A (·,1) - edge A (·,0)) := by
  have hc : ContinuousOn (fun x : S => fderiv ℝ B x e) D := fun x hx =>
    (((hb x hx).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have hi : Integrable (Function.uncurry (fun s t => fderiv ℝ B (s,t) e))
      ((volume.restrict J).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integral_integral_swap hi]
  have line (F : S → ℝ) (hf : ∀ x ∈ D, ContDiffAt ℝ 1 F x)
      (p : ℝ → S) (hp : MapsTo p J D) (cp : Continuous p) :
      IntegrableOn (fun t => F (p t)) J :=
    ContinuousOn.integrableOn_Icc fun t ht =>
      ((hf _ (hp ht)).continuousAt.comp cp.continuousAt).continuousWithinAt
  unfold edge
  rw [← integral_sub (line B hb (1,·) (fun _ h => ⟨right_mem_Icc.mpr zero_le_one,h⟩) (by fun_prop))
    (line B hb (0,·) (fun _ h => ⟨left_mem_Icc.mpr zero_le_one,h⟩) (by fun_prop)),
    ← integral_sub (line A ha (·,1) (fun _ h => ⟨h,right_mem_Icc.mpr zero_le_one⟩) (by fun_prop))
    (line A ha (·,0) (fun _ h => ⟨h,left_mem_Icc.mpr zero_le_one⟩) (by fun_prop))]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact sliceOne B hb (·,t) e (fun _ h => ⟨h,ht⟩)
      (fun s => (hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
  · apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    exact sliceOne A ha (s,·) b (fun _ h => ⟨hs,h⟩)
      (fun t => (hasDerivAt_const t s).prodMk (hasDerivAt_id' t))

lemma diffPull (W : ℂ → ℂ →L[ℝ] ℝ) (G : S → ℂ) (x v w : S)
    (hw : ContDiffAt ℝ 1 W (G x)) (hg : ContDiffAt ℝ ∞ G x) :
    fderiv ℝ (pull W G v) x w = W (G x) (fderiv ℝ (fderiv ℝ G) x w v) +
      fderiv ℝ W (G x) (fderiv ℝ G x w) (fderiv ℝ G x v) := by
  have h := ((hw.differentiableAt (by simp)).hasFDerivAt.comp x
    (hg.differentiableAt (by simp)).hasFDerivAt).clm_apply
    ((((hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt).clm_apply
      (hasFDerivAt_const v x))
  exact congrArg (fun L : S →L[ℝ] ℝ => L w) h.fderiv |>.trans (by simp)

abbrev Field2 := ℂ → ℂ →L[ℝ] ℝ

def work (W : Field2) (a : ℂ) (R : ℝ) :=
  ∫ s in Icc 0 (2*π), W (a + R * unit s) (deriv (fun t => a + R * unit t) s)

def regular (W : Field2) (U : Set ℂ) :=
  ∀ z ∈ U, ContDiffAt ℝ 1 W z ∧ curl W z = 0

/-- Vanishing-curl case of Green.green for a C¹ form. Pull back to polar
coordinates and cancel the cross derivatives on the parameter square. -/
lemma disc (W : Field2) {U : Set ℂ} (hw : regular W U)
    (a : ℂ) (R : ℝ) (hr : 0 < R) (sub : closedBall a R ⊆ U) : work W a R = 0 := by
  have im (x : S) (hx : x ∈ D) : c a R x ∈ U := by
    apply sub
    rw [mem_closedBall, c, dist_eq_norm, add_sub_cancel_left, norm_mul, lengthUnit, mul_one,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le hx.1.1)]
    exact mul_le_of_le_one_right hr.le hx.1.2
  have h (v : S) (x : S) (hx : x ∈ D) : ContDiffAt ℝ 1 (pull W (c a R) v) x :=
    (((hw _ (im x hx)).1).comp x ((cs a R).contDiffAt.of_le (by simp))).clm_apply
      (((cs a R).contDiffAt.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const)
  simp only [work, (gamma a R _).deriv]
  change (∫ s in Icc 0 (2*π), boundary W a R s) = _
  rw [← edges, ← squareOne _ _ (h e) (h b)]
  apply sub_eq_zero.mpr
  apply setIntegral_congr_fun measurableSet_Icc
  intro r hr'
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  have hz := hw _ (im (r,s) ⟨hr',hs⟩)
  have hc : ContDiffAt ℝ ∞ (c a R) (r,s) := (cs a R).contDiffAt
  dsimp only
  rw [diffPull _ _ _ b e hz.1 hc, diffPull _ _ _ e b hz.1 hc,
    hc.isSymmSndFDerivAt (by simp) e b]
  congr 1
  apply sub_eq_zero.mp
  rw [det, show fderiv ℝ W (c a R (r,s)) 1 Complex.I -
    fderiv ℝ W (c a R (r,s)) Complex.I 1 = 0 from hz.2, mul_zero]

def whirl : Field2 := project Complex.imCLM ∘ (fun z : ℂ => z⁻¹)

lemma whirl_regular (z : ℂ) (nz : z ≠ 0) : ContDiffAt ℝ 1 whirl z ∧ curl whirl z = 0 := by
  constructor
  · exact (project Complex.imCLM).contDiff.contDiffAt.comp _
      (contDiffAt_id.inv nz)
  · have hf : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) z := differentiableAt_id.inv nz
    have cr := hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    rw [curl, whirl, ((project Complex.imCLM).hasFDerivAt.comp _ cr).fderiv]
    change Complex.im ((1 * deriv (fun z : ℂ => z⁻¹) z) * Complex.I) -
      Complex.im ((Complex.I * deriv (fun z : ℂ => z⁻¹) z) * 1) = 0
    rw [one_mul, mul_one, mul_comm, sub_self]

lemma whirl_formula (z v : ℂ) :
    whirl z v = (-z.im * v.re + z.re * v.im) / (z.re ^ 2 + z.im ^ 2) := by
  change (z⁻¹ * v).im = _
  simp only [Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, sq]
  ring

def domain := {z : ℂ | ‖z‖ < 1/2} ∪ ({z : ℂ | 3/4 < ‖z‖} ∩ {z : ℂ | ‖z‖ < 2})

def island : Field2 := fun z => if ‖z‖ < 1/2 then 0 else whirl z

lemma island_regular : regular island domain := by
  intro z hz
  rcases hz with h|h
  · have e : island =ᶠ[𝓝 z] (0 : Field2) := by
      filter_upwards [continuous_norm.continuousAt.eventually
        (gt_mem_nhds (show ‖z‖ < 1/2 from h))] with w hw
      exact ite_eq_left hw
    refine ⟨(contDiffAt_const (c := (0 : ℂ →L[ℝ] ℝ))).congr_of_eventuallyEq e, ?_⟩
    rw [curl,e.fderiv_eq]
    change fderiv ℝ (fun _ : ℂ => (0 : ℂ →L[ℝ] ℝ)) z 1 Complex.I - _ = _
    simp
  · have h' : 3/4 < ‖z‖ := h.1
    have e : island =ᶠ[𝓝 z] whirl := by
      filter_upwards [continuous_norm.continuousAt.eventually
        (lt_mem_nhds (show 1/2 < ‖z‖ by linarith))] with w hw
      exact ite_eq_right (not_lt_of_ge (le_of_lt hw))
    have r := whirl_regular z (norm_pos_iff.mp (by linarith))
    refine ⟨r.1.congr_of_eventuallyEq e, ?_⟩
    rw [curl,e.fderiv_eq]
    exact r.2

lemma work_unit (W : Field2) (hw : ∀ z, ‖z‖ = 1 → W z = whirl z) :
    work W 0 1 = 2*π := by
  have e (s : ℝ) : W (unit s) (unit s * Complex.I) = 1 := by
    rw [hw _ (lengthUnit _)]
    change ((unit s)⁻¹ * (unit s * Complex.I)).im = 1
    have nz : unit s ≠ 0 := norm_ne_zero_iff.mp (by simp [lengthUnit])
    rw [inv_mul_cancel_left₀ nz, Complex.I_im]
  simp only [work, (gamma 0 1 _).deriv]
  simp only [Complex.ofReal_one,one_mul,zero_add,e]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  simp

/-- Option two holds on every disc. A single open domain witnesses failure
of the other three, even with a full neighbourhood of the centre included. -/
theorem certificate :
    (∀ (U : Set ℂ), IsOpen U → ∀ (W : Field2), regular W U →
      ∀ a R, 0 < R → closedBall a R ⊆ U → work W a R = 0) ∧
    (∀ z v : ℂ, whirl z v = (-z.im * v.re + z.re * v.im) / (z.re ^ 2 + z.im ^ 2)) ∧
    regular whirl {z | z ≠ 0} ∧ work whirl 0 1 = 2*π ∧
    IsOpen domain ∧ (0 : ℂ) ∈ domain ∧ sphere (0 : ℂ) 1 ⊆ domain ∧
    regular island domain ∧ work island 0 1 = 2*π ∧ work island 0 1 ≠ 0 := by
  have h : work island 0 1 = 2*π :=
    work_unit _ (fun z hz => ite_eq_right (by rw [hz]; norm_num))
  refine ⟨fun _ _ W hw => disc W hw, whirl_formula, fun z hz => whirl_regular z hz,
    work_unit _ (fun _ _ => rfl), ?_, ?_, ?_, island_regular, h, by rw [h]; positivity⟩
  · exact (isOpen_lt continuous_norm continuous_const).union
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  · left; simp
  · intro z hz
    right
    simp only [mem_sphere,dist_zero_right] at hz
    simp only [mem_inter_iff, mem_ofPred_eq,hz]
    norm_num

end
end Arche.Lessons.Astra.ClaimsDevAnaFluxGreenTheWheelKnows2.Island

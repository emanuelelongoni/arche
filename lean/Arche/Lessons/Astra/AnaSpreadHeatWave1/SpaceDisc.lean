import Arche.Lessons.Forms.Divergence
import Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceDefs

open MeasureTheory Set Filter Real Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceDisc
open Arche.Lessons.Pde.MeanValue SpaceDefs
open Arche.Lessons.Forms.Divergence (directional avg)

def xy : E 3 →L[ℝ] E 2 := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 fun i : Fin 2 => x i.castSucc
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

lemma decomp (x : E 3) : ‖x‖^2 = ‖xy x‖^2 + (x 2)^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  rfl

def v : E 3 := EuclideanSpace.single 2 1
lemma nv : ‖v‖ = 1 := by simp [v]
lemma xv : xy v = 0 := by
  ext i
  change v i.castSucc = 0
  fin_cases i <;> simp [v]

def top (r : ℝ) (y : E 2) := √(r^2 - ‖y‖^2)

lemma slices {r : ℝ} (hr : 0 < r) (h : E 2 → ℝ) (hc : Continuous h) :
    (∫ x in ball (0:E 3) r, h (xy x)) = ∫ y in ball (0:E 2) r, 2 * top r y * h y := by
  let a := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  let P := fun z : ℝ × (Fin 2 → ℝ) => WithLp.toLp 2 (a.symm z)
  have pm : MeasurePreserving P (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (Fin 3)).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm a)
  have pe : MeasurableEmbedding P := (MeasurableEquiv.toLp 2 _).measurableEmbedding.comp
    a.symm.measurableEmbedding
  let F := (ball (0:E 3) r).indicator (fun x => h (xy x))
  have hi : Integrable F := (integrable_indicator_iff measurableSet_ball).mpr
    (((hc.comp xy.continuous).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall)
  rw [← integral_indicator measurableSet_ball, ← pm.integral_comp pe F,
    integral_prod_symm (fun z => F (P z)) (pm.integrable_comp_of_integrable hi),
    ← integral_indicator measurableSet_ball,
    ← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  let y : E 2 := WithLp.toLp 2 w
  have exy (t : ℝ) : xy (P (t,w)) = y := by
    ext i
    change ((2:Fin 3).insertNth (α := fun _ => ℝ) t w) i.castSucc = w i
    rw [show i.castSucc = (2:Fin 3).succAbove i by fin_cases i <;> rfl]
    simp
  have ez (t : ℝ) : P (t,w) 2 = t := by
    change ((2:Fin 3).insertNth (α := fun _ => ℝ) t w) 2 = t
    simp
  have eq (t : ℝ) : F (P (t,w)) =
      (Ioo (-top r y) (top r y)).indicator (fun _ => h y) t := by
    have iff : P (t,w) ∈ ball (0:E 3) r ↔ t ∈ Ioo (-top r y) (top r y) := by
      rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) hr.le, decomp, exy, ez,
        mem_Ioo, ← abs_lt, top, Real.lt_sqrt (abs_nonneg _), sq_abs]
      constructor <;> intro <;> linarith
    simp only [F, indicator, iff, exy]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Ioo, setIntegral_const, Real.volume_real_Ioo, smul_eq_mul]
  by_cases hy : y ∈ ball (0:E 2) r
  · rw [indicator_of_mem hy]
    congr 1
    unfold top
    rw [max_eq_left (by linarith [sqrt_nonneg (r^2-‖y‖^2)])]
    ring
  rw [indicator_of_notMem hy]
  have n : r ≤ ‖y‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hy)
  simp [top, Real.sqrt_eq_zero_of_nonpos (show r^2-‖y‖^2 ≤ 0 by nlinarith)]

/- Integrate the vertical derivative of z h(x,y) over the ball. The two heights of
   each vertical chord give the factor 2 on the disc. The corresponding sphere flux
   weights each direction by the square of its last coordinate. -/
lemma weighted {r : ℝ} (hr : 0 < r) (h : E 2 → ℝ) (hc : Continuous h) :
    (∫ y in ball (0:E 2) r, 2 * top r y * h y) =
      ∫ θ : S 3, (r^3 * (θ.val 2)^2) * h (xy (r • θ.val)) ∂σ 3 := by
  let f := fun x : E 3 => x 2 * h (xy x)
  have hd (x : E 3) (_ : x ∈ ball (0:E 3) r) :
      HasDerivAt (fun t : ℝ => f (x + t • v)) (h (xy x)) 0 := by
    simp only [f, map_add, map_smul, xv, smul_zero, add_zero, PiLp.add_apply, PiLp.smul_apply]
    simpa [v, smul_eq_mul] using (((hasDerivAt_id' (0:ℝ)).const_add (x 2)).mul_const (h (xy x)))
  rw [← slices hr h hc, directional hr nv (show Continuous f by unfold f; fun_prop)
    (show Continuous (fun x => h (xy x)) from hc.comp xy.continuous) hd, avg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  simp [f, v, EuclideanSpace.inner_single_right]
  ring

def A (r : ℝ) (y : E 2) := ENNReal.ofReal (2 * top r y)
def W (r : ℝ) (θ : S 3) := ENNReal.ofReal (r^3 * (θ.val 2)^2)
def P (r : ℝ) (θ : S 3) := xy (r • θ.val)
lemma ma (r : ℝ) : Measurable (A r) := by unfold A top; fun_prop
lemma mw (r : ℝ) : Measurable (W r) := by unfold W; fun_prop
lemma cp (r : ℝ) : Continuous (P r) := by unfold P; fun_prop

lemma push {r : ℝ} (hr : 0 < r) :
    (volume.restrict (ball (0:E 2) r)).withDensity (A r) =
    ((σ 3).withDensity (W r)).map (P r) := by
  have c : Continuous fun y => 2 * top r y := by unfold top; fun_prop
  have d : Continuous fun θ : S 3 => r^3 * (θ.val 2)^2 := by fun_prop
  let : IsFiniteMeasure ((volume.restrict (ball (0:E 2) r)).withDensity (A r)) :=
    isFiniteMeasure_withDensity_ofReal
      ((c.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
        ball_subset_closedBall).hasFiniteIntegral
  let : IsFiniteMeasure ((σ 3).withDensity (W r)) :=
    isFiniteMeasure_withDensity_ofReal (d.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map (cp r).measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (ma r) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul (mw r) (by simp [W])]
  have a (x : E 2) : (A r x).toReal = 2 * top r x := ENNReal.toReal_ofReal (by unfold top; positivity)
  have b (θ : S 3) : (W r θ).toReal = r^3 * (θ.val 2)^2 := ENNReal.toReal_ofReal (by positivity)
  simp only [a,b,smul_eq_mul]
  exact weighted hr f f.continuous

lemma equator : ∀ᵐ θ : S 3 ∂σ 3, θ.val 2 ≠ 0 := by
  have m : MeasurableSet {x : S 3 | ⟪v, x.val⟫ = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  have h : σ 3 {x : S 3 | ⟪v,x.val⟫ = 0} = 0 := by
    rw [σ, Measure.toSphere_apply' _ m]
    refine mul_eq_zero_of_right _ (measure_mono_null (t := ((ℝ ∙ v)ᗮ : Submodule ℝ (E 3))) ?_ ?_)
    · rintro _ ⟨r, -, _, ⟨y, hy, rfl⟩, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hy)
    · refine Measure.addHaar_submodule _ _ fun e => ?_
      have : v ∈ (ℝ ∙ v)ᗮ := e ▸ Submodule.mem_top
      have z := inner_self_eq_zero.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp this)
      simpa [z] using nv
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with θ ht
  simpa [v, EuclideanSpace.inner_single_left] using ht

lemma area : (σ 3).real univ = 4 * π := by
  rw [σ, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
    measureReal_def, EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]
  push_cast
  ring

/- Test the resulting measure identity with h divided by the squared height.
   The equator has zero area, so this cancels the sphere weight almost everywhere. -/
lemma projection {r : ℝ} (hr : 0 < r) (h : E 2 → ℝ) (hc : Continuous h) :
    IntegrableOn (fun y => h y / top r y) (ball 0 r) ∧
    2 * (∫ y in ball (0:E 2) r, h y / top r y) =
      r * ∫ θ : S 3, h (P r θ) ∂σ 3 := by
  let g := fun y => h y / top r y ^ 2
  have mg : Measurable g := by unfold g top; fun_prop
  have a : ∀ᵐ y ∂volume.restrict (ball (0:E 2) r),
      (A r y).toReal • g y = 2 * (h y / top r y) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [A, ENNReal.toReal_ofReal (by unfold top; positivity), smul_eq_mul]
    have np : 0 < top r y :=
      sqrt_pos_of_pos (sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg _) hr.le).mpr (mem_ball_zero_iff.mp hy)))
    unfold g
    field_simp
  have b : ∀ᵐ θ ∂σ 3, (W r θ).toReal • g (P r θ) = r * h (P r θ) := by
    filter_upwards [equator] with θ hn
    have s : ‖r • θ.val‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp θ.property,
        mul_one]
    have d := decomp (r • θ.val)
    rw [s, PiLp.smul_apply, smul_eq_mul] at d
    have eq : r^2 - ‖P r θ‖^2 = (r*θ.val 2)^2 := by unfold P; linarith
    rw [W, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    unfold g top
    rw [eq, sq_sqrt (sq_nonneg _)]
    field_simp
  have fin : ∀ᵐ y ∂volume.restrict (ball (0:E 2) r), A r y < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have fw : ∀ᵐ θ ∂σ 3, W r θ < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  constructor
  · have i : Integrable g (((σ 3).withDensity (W r)).map (P r)) := by
      rw [integrable_map_measure mg.aestronglyMeasurable (cp r).measurable.aemeasurable,
        integrable_withDensity_iff_integrable_smul' (mw r) fw]
      exact ((hc.comp (cp r)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) |>.const_mul r).congr (b.mono fun _ e => e.symm)
    rw [← push hr, integrable_withDensity_iff_integrable_smul' (ma r) fin] at i
    simpa [IntegrableOn] using ((i.congr a).const_mul (2:ℝ)⁻¹)
  rw [← integral_const_mul, ← integral_const_mul r, ← integral_congr_ae a, ← integral_congr_ae b,
    ← integral_withDensity_eq_integral_toReal_smul (ma r) fin, push hr,
    integral_map (cp r).measurable.aemeasurable mg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (mw r) fw]

def planar (γ : E 2 → ℝ) (c : ℝ) (x : E 2) (t : ℝ) :=
  1 / (2*π*c) * ∫ y in ball (0:E 2) (c*t), γ (x+y) / √(c^2*t^2-‖y‖^2)

lemma formula {γ : E 2 → ℝ} (hg : Continuous γ) {c : ℝ} (hc : 0 < c) (x : E 3)
    {t : ℝ} (ht : 0 ≤ t) :
    t * m (γ ∘ xy) x (c*t) = planar γ c (xy x) t := by
  rcases ht.eq_or_lt with h | h
  · subst t; simp [planar]
  have j := (projection (mul_pos hc h) (fun y => γ (xy x + y)) (by fun_prop)).2
  unfold m planar
  simp only [Function.comp_apply, map_add, area]
  simp only [P,top,mul_pow] at j
  rw [mul_comm c t, mul_comm (c^2) (t^2)] at j
  field_simp
  linarith

lemma positive {γ : E 2 → ℝ} (hg : Continuous γ) {c : ℝ} (hc : 0 < c) (x : E 2)
    {ρ t : ℝ} (h0 : ∀ y, 0 ≤ γ y) (h1 : γ ≠ 0) (h2 : ∀ y, ρ < ‖y‖ → γ y = 0)
    (ht : ‖x‖ + ρ < c*t) : 0 < planar γ c x t := by
  obtain ⟨w,hw⟩ := Function.ne_iff.mp h1
  change γ w ≠ 0 at hw
  have hw' : ‖w‖ ≤ ρ := le_of_not_gt fun h => hw (h2 w h)
  have hp : 0 < c*t := by linarith [norm_nonneg x, norm_nonneg w]
  have hg' : Continuous (fun y => γ (x+y)) := by fun_prop
  have hi := (projection hp _ hg').1
  unfold planar
  rw [← mul_pow]
  refine mul_pos (by positivity) ((setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (fun y => div_nonneg (h0 (x+y)) (sqrt_nonneg _))) hi).mpr ?_)
  let U := {y | γ (x+y) ≠ 0} ∩ ball (0:E 2) (c*t)
  have ho : IsOpen U := (isOpen_ne_fun hg' continuous_const).inter isOpen_ball
  have hu : U.Nonempty := by
    refine ⟨w-x, ?_, mem_ball_zero_iff.mpr ((norm_sub_le _ _).trans_lt (by linarith))⟩
    change γ (x+(w-x)) ≠ 0
    rwa [add_sub_cancel]
  refine (ho.measure_pos volume hu).trans_le (measure_mono ?_)
  intro y hy
  exact ⟨div_ne_zero hy.1 (sqrt_pos_of_pos (sub_pos.mpr
    ((sq_lt_sq₀ (norm_nonneg _) hp.le).mpr (mem_ball_zero_iff.mp hy.2)))).ne',hy.2⟩

def plane : E 2 →L[ℝ] E 3 := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 ![x 0, x 1, (0:ℝ)]
    map_add' := by intros; ext i; fin_cases i <;> simp
    map_smul' := by intros; ext i; fin_cases i <;> simp }

@[simp] lemma xy_plane (x : E 2) : xy (plane x) = x := by
  ext i
  fin_cases i <;> rfl

lemma dxy {f : E 2 → ℝ} (hf : Differentiable ℝ f) (i : Fin 2) :
    D (f ∘ xy) i.castSucc = (D f i) ∘ xy := by
  funext x
  have eq : xy (e i.castSucc) = e i := by
    ext j
    change e i.castSucc j.castSucc = e i j
    fin_cases i <;> fin_cases j <;> simp [e]
  rw [D, fderiv_comp x (hf _) (xy.differentiableAt), xy.fderiv, ContinuousLinearMap.comp_apply, eq]
  rfl

lemma lapPlane {f : E 2 → ℝ} (hf : ContDiff ℝ 2 f) (x : E 3) :
    lap (f ∘ xy) x = ∑ i, D (D f i) i (xy x) := by
  have dd (i : Fin 2) : D (D (f ∘ xy) i.castSucc) i.castSucc = (D (D f i) i) ∘ xy := by
    rw [dxy (hf.differentiable (by norm_num)), dxy ((smoothD hf i).differentiable one_ne_zero)]
  have z : D (f ∘ xy) 2 = 0 := by
    funext y
    rw [D, fderiv_comp y (hf.differentiable (by norm_num) _) xy.differentiableAt,
      xy.fderiv, ContinuousLinearMap.comp_apply, show xy (e (2:Fin 3)) = 0 from xv, map_zero]
    rfl
  unfold lap
  rw [Fin.sum_univ_castSucc, show Fin.last 2 = (2 : Fin 3) by rfl, z]
  simp only [dd, Function.comp_apply]
  simp [D]

theorem step6 {γ : E 2 → ℝ} (hg : Continuous γ) {c : ℝ} (hc : 0 < c)
    {u : E 3 → ℝ → ℝ} (hu : ∀ x t, 0 ≤ t → u x t = t * m (γ ∘ xy) x (c*t))
    (hs : ∀ t : ℝ, 0 < t → ContDiff ℝ 2 (fun y => u y t))
    (he : ∀ x t, 0 < t → deriv (deriv (u x)) t = c^2 * lap (fun y => u y t) x) :
    (∀ x t, 0 ≤ t → u x t = planar γ c (xy x) t) ∧
    (∀ ρ : ℝ, (∀ y, 0 ≤ γ y) → γ ≠ 0 → (∀ y, ρ < ‖y‖ → γ y = 0) →
      ∀ x t, ‖xy x‖ + ρ < c*t → 0 < u x t) ∧
    (∀ x t, 0 < t → deriv (deriv (planar γ c x)) t =
      c^2 * ∑ i, D (D (fun y => planar γ c y t) i) i x) := by
  have hf (x t) (ht : 0 ≤ t) := (hu x t ht).trans (formula hg hc x ht)
  refine ⟨hf, ?_, ?_⟩
  · intro ρ h0 h1 h2 x t ht
    obtain ⟨w,hw⟩ := Function.ne_iff.mp h1
    have hw' : ‖w‖ ≤ ρ := le_of_not_gt fun h => hw (h2 w h)
    have hp : 0 < t := pos_of_mul_pos_right
      (by linarith [norm_nonneg (xy x), norm_nonneg w] : 0 < c*t) hc.le
    rw [hf x t hp.le]
    exact positive hg hc _ h0 h1 h2 ht
  intro x t ht
  have e : u (plane x) =ᶠ[nhds t] planar γ c x := by
    filter_upwards [lt_mem_nhds ht] with s h
    simpa using hf (plane x) s h.le
  let f := fun y => planar γ c y t
  have cf : ContDiff ℝ 2 f := by
    have ef : f = (fun z => u z t) ∘ plane := by
      funext y
      simpa [f] using (hf (plane y) t ht.le).symm
    rw [ef]
    exact (hs t ht).comp plane.contDiff
  have eu : (fun z => u z t) = f ∘ xy := funext fun z => hf z t ht.le
  rw [← e.deriv.deriv.eq_of_nhds, he _ _ ht, eu, lapPlane cf, xy_plane]

end Arche.Lessons.Astra.AnaSpreadHeatWave1.SpaceDisc

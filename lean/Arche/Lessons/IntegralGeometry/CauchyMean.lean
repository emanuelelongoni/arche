import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The mean of the absolute value of a coordinate on the sphere

Step 2 of `geo.integral.cauchy-surface.proof`: `∫ |⟨n,u⟩| dσ(u) = 2π` for every unit vector `n`.
-/

namespace Arche.Lessons.IntegralGeometry.CauchyMean
open Set Real MeasureTheory Metric Measure
open scoped ENNReal RealInnerProductSpace
noncomputable section

/-- The space `ℝ³`. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The measure `σ` on the unit sphere of `ℝ³`. -/
def area : Measure (sphere (0 : Space) 1) := (volume : Measure Space).toSphere

instance : IsFiniteMeasure area := by unfold area; infer_instance

lemma dim_space : Module.finrank ℝ Space = 3 := by simp

/-- `σ(𝕊) = 4π`. -/
theorem area_univ : area.real univ = 4*π := by
  rw [area,toSphere_real_apply_univ,dim_space,measureReal_def,EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]
  push_cast; ring

/-- The integral of `|x₁|` over the unit ball in polar coordinates: `I/4`. -/
lemma polar (n : Space) : ∫⁻ x in ball (0 : Space) 1, ENNReal.ofReal |⟪n,x⟫| =
    (∫⁻ u : sphere (0 : Space) 1, ENNReal.ofReal |⟪n,u.1⟫| ∂area) * ENNReal.ofReal (1/4) := by
  let R : Ioi (0:ℝ) → ℝ≥0∞ := fun r => (Iio (1:ℝ)).indicator (fun r => ENNReal.ofReal r) r.1
  let F : sphere (0 : Space) 1 × Ioi (0:ℝ) → ℝ≥0∞ := fun q => ENNReal.ofReal |⟪n,q.1.1⟫| * R q.2
  have hR : Measurable R :=
    (ENNReal.measurable_ofReal.indicator measurableSet_Iio).comp measurable_subtypeVal
  have hI : Measurable fun u : sphere (0 : Space) 1 => ENNReal.ofReal |⟪n,u.1⟫| :=
    (Continuous.measurable (by fun_prop :
      Continuous fun u : sphere (0 : Space) 1 => |⟪n,u.1⟫|)).ennreal_ofReal
  have hF : Measurable F := (hI.comp measurable_fst).mul (hR.comp measurable_snd)
  have mp := measurePreserving_homeomorphUnitSphereProd (volume : Measure Space)
  have h1 := mp.lintegral_comp hF
  rw [dim_space] at h1
  have h2 : ∀ x : ({0}ᶜ : Set Space), F (homeomorphUnitSphereProd Space x) =
      (ball (0 : Space) 1).indicator (fun x => ENNReal.ofReal |⟪n,x⟫|) x.1 := by
    rintro ⟨x,hx⟩
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [F,R,homeomorphUnitSphereProd_apply_fst_coe,homeomorphUnitSphereProd_apply_snd_coe]
    by_cases hb : ‖x‖ < 1
    · rw [indicator_of_mem (show ‖x‖ ∈ Iio (1:ℝ) from hb),
        indicator_of_mem (show x ∈ ball (0 : Space) 1 by simpa using hb),
        ← ENNReal.ofReal_mul (abs_nonneg _),real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr hn)]
      congr 1; field_simp
    · rw [indicator_of_notMem (show ‖x‖ ∉ Iio (1:ℝ) from hb),
        indicator_of_notMem (show x ∉ ball (0 : Space) 1 by simpa using hb),mul_zero]
  simp_rw [h2] at h1
  rw [lintegral_subtype_comap (measurableSet_singleton _).compl
      (fun x => (ball (0 : Space) 1).indicator (fun x => ENNReal.ofReal |⟪n,x⟫|) x),
    restrict_compl_singleton,lintegral_indicator measurableSet_ball] at h1
  rw [h1,lintegral_prod_mul hI.aemeasurable hR.aemeasurable]
  congr 1
  have hd : Measurable fun r : Ioi (0:ℝ) => ENNReal.ofReal (r.1^2) := by fun_prop
  rw [show 3-1 = 2 from rfl,volumeIoiPow,lintegral_withDensity_eq_lintegral_mul _ hd hR]
  simp only [Pi.mul_apply,R]
  rw [lintegral_subtype_comap measurableSet_Ioi (fun r : ℝ => ENNReal.ofReal (r^2) *
    (Iio (1:ℝ)).indicator (fun r => ENNReal.ofReal r) r)]
  have h3 : ∀ r ∈ Ioi (0:ℝ), ENNReal.ofReal (r^2) * (Iio (1:ℝ)).indicator (fun r => ENNReal.ofReal r) r =
      (Iio (1:ℝ)).indicator (fun r => ENNReal.ofReal (r^3)) r := by
    intro r hr
    have hr' : 0 < r := hr
    by_cases h : r ∈ Iio (1:ℝ)
    · rw [indicator_of_mem h,indicator_of_mem h,← ENNReal.ofReal_mul (by positivity)]; congr 1
    · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ioi h3,setLIntegral_indicator measurableSet_Iio,
    inter_comm,Ioi_inter_Iio,setLIntegral_congr Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_pow 3).1
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun r hr => pow_nonneg hr.1.le 3)),
    ← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  norm_num

/-- A slice of the unit ball with constant `x₁ = t` is a disc of radius `√(1-t²)`. -/
lemma disc (t : ℝ) : volume {y : Fin 2 → ℝ | t^2+(y 0^2+y 1^2) < 1} = ENNReal.ofReal (π*(1-t^2)) := by
  have hm : MeasurableSet {y : Fin 2 → ℝ | t^2+(y 0^2+y 1^2) < 1} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [← (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm.nullMeasurableSet]
  have e : (WithLp.ofLp ⁻¹' {y : Fin 2 → ℝ | t^2+(y 0^2+y 1^2) < 1} : Set (EuclideanSpace ℝ (Fin 2)))
      = ball 0 √(1-t^2) := by
    ext y
    rw [mem_preimage,mem_ofPred_eq,mem_ball_zero_iff,Real.lt_sqrt (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    constructor <;> intro h <;> linarith
  rw [e,EuclideanSpace.volume_ball_fin_two,← ENNReal.ofReal_pow (sqrt_nonneg _)]
  rcases le_total 0 (1-t^2) with h|h
  · rw [sq_sqrt h,mul_comm π,ENNReal.ofReal_mul h]
  · rw [sqrt_eq_zero_of_nonpos h,ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos pi_pos.le h)]
    simp

lemma one_dim : ∫ t in (-1:ℝ)..1, |t| * (π*(1-t^2)) = π/2 := by
  have hc : Continuous fun t : ℝ => |t| * (π*(1-t^2)) := by fun_prop
  have h1 : ∫ t in (0:ℝ)..1, |t| * (π*(1-t^2)) = π/4 := by
    have : EqOn (fun t : ℝ => |t| * (π*(1-t^2))) (fun t => π*(t-t^3)) (uIcc 0 1) := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      simp only [abs_of_nonneg ht.1]; ring
    rw [intervalIntegral.integral_congr this,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
        (intervalIntegral.intervalIntegrable_pow 3),integral_id,integral_pow]
    norm_num; ring
  have h2 : ∫ t in (-1:ℝ)..0, |t| * (π*(1-t^2)) = π/4 := by
    rw [← h1]
    have := intervalIntegral.integral_comp_neg (a := 0) (b := 1) fun t : ℝ => |t| * (π*(1-t^2))
    simpa using this.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),h1,h2]
  ring

/-- The same integral from the slices with constant `x₁`: `π/2`. -/
lemma slices : ∫⁻ x in ball (0 : Space) 1, ENNReal.ofReal |x 0| = ENNReal.ofReal (π/2) := by
  have mp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).comp
    (PiLp.volume_preserving_ofLp (Fin 3))
  let D : Set (ℝ × (Fin 2 → ℝ)) := {q | q.1^2+(q.2 0^2+q.2 1^2) < 1}
  have hD : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  let G : ℝ × (Fin 2 → ℝ) → ℝ≥0∞ := D.indicator fun q => ENNReal.ofReal |q.1|
  have hG : Measurable G := Measurable.indicator (by fun_prop) hD
  have h1 := mp.lintegral_comp hG
  have h2 : ∀ x : Space, G ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0 ∘ WithLp.ofLp) x) =
      (ball (0 : Space) 1).indicator (fun x => ENNReal.ofReal |x 0|) x := by
    intro x
    have iff : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0 ∘ WithLp.ofLp) x ∈ D ↔
        x ∈ ball (0 : Space) 1 := by
      rw [mem_ball_zero_iff,← sq_lt_one_iff₀ (norm_nonneg _),EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three]
      change x 0^2+(x 1^2+x 2^2) < 1 ↔ _
      rw [add_assoc]
    by_cases h : x ∈ ball (0 : Space) 1
    · rw [indicator_of_mem h]; exact indicator_of_mem (iff.mpr h) _
    · rw [indicator_of_notMem h]; exact indicator_of_notMem (mt iff.mp h) _
  simp_rw [h2] at h1
  rw [lintegral_indicator measurableSet_ball] at h1
  rw [h1]
  change ∫⁻ q, G q ∂((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) = _
  rw [lintegral_prod _ hG.aemeasurable]
  have h3 : ∀ t : ℝ, ∫⁻ y, G (t,y) = (Ioc (-1:ℝ) 1).indicator
      (fun t => ENNReal.ofReal (|t| * (π*(1-t^2)))) t := by
    intro t
    have hm : MeasurableSet {y : Fin 2 → ℝ | t^2+(y 0^2+y 1^2) < 1} :=
      measurableSet_lt (by fun_prop) measurable_const
    have e : ∀ y, G (t,y) = {y : Fin 2 → ℝ | t^2+(y 0^2+y 1^2) < 1}.indicator
        (fun _ => ENNReal.ofReal |t|) y := fun y => rfl
    simp_rw [e]
    rw [lintegral_indicator_const hm,disc,← ENNReal.ofReal_mul (abs_nonneg _)]
    by_cases ht : t ∈ Ioc (-1:ℝ) 1
    · rw [indicator_of_mem ht]
    · rw [indicator_of_notMem ht,ENNReal.ofReal_eq_zero]
      have : 1 ≤ t^2 := by
        rw [one_le_sq_iff_one_le_abs,le_abs']
        by_contra hc
        push Not at hc
        exact ht ⟨hc.1,hc.2.le⟩
      exact mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos pi_pos.le (by linarith))
  simp_rw [h3]
  have hc : Continuous fun t : ℝ => |t| * (π*(1-t^2)) := by fun_prop
  rw [lintegral_indicator measurableSet_Ioc,← ofReal_integral_eq_lintegral_ofReal
      (hc.intervalIntegrable (-1) 1).1
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht => ?_)),
    ← intervalIntegral.integral_of_le (by norm_num),one_dim]
  have : t^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  exact mul_nonneg (abs_nonneg _) (mul_nonneg pi_pos.le (by linarith))

/-- Step 2: `∫ |⟨n,u⟩| dσ(u) = 2π`. -/
theorem mean {n : Space} (hn : ‖n‖ = 1) :
    ∫ u : sphere (0 : Space) 1, |⟪n,u.1⟫| ∂area = 2*π := by
  let e : Space := EuclideanSpace.single 0 1
  let L := (ℝ ∙ (n-e))ᗮ.reflection
  have hL : L n = e := Submodule.reflection_sub (by rw [hn]; simp [e])
  have h1 : ∫⁻ x in ball (0 : Space) 1, ENNReal.ofReal |⟪n,x⟫| = ENNReal.ofReal (π/2) := by
    rw [← slices]
    have := L.measurePreserving.setLIntegral_comp_preimage_emb L.toHomeomorph.measurableEmbedding
      (fun x => ENNReal.ofReal |x 0|) (ball 0 1)
    rw [← this]
    have hb : L ⁻¹' ball 0 1 = ball 0 1 := by ext x; simp
    rw [hb]
    apply lintegral_congr; intro x
    rw [← L.inner_map_map,hL]
    simp [e,EuclideanSpace.inner_single_left]
  rw [polar] at h1
  have hc : Continuous fun u : sphere (0 : Space) 1 => |⟪n,u.1⟫| := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (.of_forall fun _ => abs_nonneg _),← ENNReal.ofReal_mul (integral_nonneg fun _ => abs_nonneg _)] at h1
  have h2 := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (integral_nonneg fun _ => abs_nonneg _)
    (by norm_num)) (by positivity)).mp h1
  linarith

end
end Arche.Lessons.IntegralGeometry.CauchyMean

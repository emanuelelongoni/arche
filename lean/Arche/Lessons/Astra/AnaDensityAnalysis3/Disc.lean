import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.AnaDensityAnalysis3.Disc
open Set MeasureTheory Real
open scoped ENNReal

def unif : Measure ℝ := volume.restrict (Icc 0 1)

def angle : Measure ℝ := (volume.restrict (Ico 0 (2*π))).withDensity
  (fun _ => ENNReal.ofReal (1 / (2*π)))

def point (μ : Measure ℝ) : Measure ℂ := (μ.prod angle).map Complex.polarCoord.symm

def disc := Metric.closedBall (0 : ℂ) 1

lemma mp : Measurable Complex.polarCoord.symm := by
  simp_rw [show (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
    (fun p => p.1 * (Real.cos p.2 + Real.sin p.2 * Complex.I)) from
    funext Complex.polarCoord_symm_apply]
  fun_prop

lemma shift : angle = Measure.map (fun x : ℝ => x + π)
    ((volume.restrict (Ioo (-π) π)).withDensity (fun _ => ENNReal.ofReal (1 / (2*π)))) := by
  unfold angle
  rw [withDensity_const,withDensity_const,Measure.map_smul _ (by fun_prop)]
  congr 1
  have E : (fun x : ℝ => x + π) ⁻¹' Ioo 0 (2 * π) = Ioo (-π) π := by
    ext x
    simp only [mem_preimage,mem_Ioo]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [← E, ← Measure.restrict_map (by fun_prop) measurableSet_Ioo,
    map_add_right_eq_self,Measure.restrict_congr_set Ioo_ae_eq_Ico]

lemma shifted (μ : Measure ℝ) :
    point μ = (μ.prod ((volume.restrict (Ioo (-π) π)).withDensity
      (fun _ => ENNReal.ofReal (1 / (2*π))))).map (fun p => - Complex.polarCoord.symm p) := by
  unfold point
  rw [shift, ← Measure.map_id (μ := μ), Measure.map_prod_map _ _ measurable_id (by fun_prop),
    Measure.map_map mp (by fun_prop),Measure.map_id]
  congr 1
  ext p
  simp [Real.sin_add_pi,Real.cos_add_pi]
  ring

theorem law {w d : ℝ → ℝ} (mw : Measurable w) (md : Measurable d)
    (hw : ∀ r : ℝ, 0 < r → 0 ≤ w r)
    (hd : ∀ r : ℝ, 0 < r → w r * (1/(2*π)) = r * d r) :
    point (unif.withDensity (fun x => ENNReal.ofReal (w x))) =
      (volume.restrict disc).withDensity (fun z => ENNReal.ofReal (d ‖z‖)) := by
  rw [shifted, prod_withDensity (by fun_prop) measurable_const]
  unfold unif
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,Measure.prod_restrict,
    ← Measure.volume_eq_prod]
  apply Measure.ext_of_lintegral
  intro f mf
  have negm : Measurable (fun p => - Complex.polarCoord.symm p) := mp.neg
  rw [lintegral_map mf negm,lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
    (by fun_prop),lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) mf]
  let g := fun z : ℂ => ENNReal.ofReal (d ‖z‖) * f z
  have M : MeasurableSet disc := measurableSet_closedBall
  change _ = ∫⁻ z in disc, g z
  rw [← lintegral_indicator M, ← lintegral_neg_eq_self (disc.indicator g), ← Complex.lintegral_comp_polarCoord_symm,
    polarCoord_target]
  let F := fun p : ℝ × ℝ => ENNReal.ofReal (w p.1) * ENNReal.ofReal (1/(2*π)) *
    f (-Complex.polarCoord.symm p)
  let A := Ioc (0 : ℝ) 1 ×ˢ Ioo (-π) π
  let T := Ioi (0 : ℝ) ×ˢ Ioo (-π) π
  have H : A ⊆ T := prod_mono Ioc_subset_Ioi_self Subset.rfl
  have MA : MeasurableSet A := measurableSet_Ioc.prod measurableSet_Ioo
  change (∫⁻ p in A, F p) = _
  rw [← inter_eq_self_of_subset_left H, ← setLIntegral_indicator MA F]
  apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  have pos : 0 < p.1 := hp.1
  have E : ‖-Complex.polarCoord.symm p‖ = p.1 := by
    rw [norm_neg,Complex.norm_polarCoord_symm,abs_of_pos pos]
  have e : -Complex.polarCoord.symm p ∈ disc ↔ p ∈ A := by
    simp [disc,Metric.mem_closedBall,abs_of_pos pos,A,pos,hp.2]
  change _ = ENNReal.ofReal p.1 • disc.indicator g (-Complex.polarCoord.symm p)
  by_cases k : p ∈ A
  · rw [indicator_of_mem k,indicator_of_mem (e.mpr k)]
    unfold F g
    rw [E,smul_eq_mul,← ENNReal.ofReal_mul (hw p.1 pos),hd p.1 pos,
      ENNReal.ofReal_mul pos.le,mul_assoc]
  · rw [indicator_of_notMem k,indicator_of_notMem (mt e.mp k),smul_zero]

lemma sqrtLaw : unif.map Real.sqrt =
    unif.withDensity (fun r => ENNReal.ofReal (2*r)) := by
  let S := Icc (0 : ℝ) 1
  let sqr := fun r : ℝ => r^2
  have E : sqr '' S = S := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨sq_nonneg _,pow_le_one₀ ht.1 ht.2⟩
    · intro hx
      exact ⟨√x,⟨Real.sqrt_nonneg _,Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hx.2⟩⟩,
        Real.sq_sqrt hx.1⟩
  have D : ∀ x ∈ S, HasDerivWithinAt sqr (2*x) S x := by
    intro x _
    simpa [sqr] using (hasDerivAt_pow 2 x).hasDerivWithinAt (s := S)
  have M : MonotoneOn sqr S := fun x hx y _ h => pow_le_pow_left₀ hx.1 h _
  apply Measure.ext_of_lintegral
  intro f mf
  rw [lintegral_map mf (by fun_prop),lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) mf]
  have H := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Icc D M
    (fun x => f (√x))
  rw [E] at H
  refine H.trans (setLIntegral_congr_fun measurableSet_Icc ?_)
  intro x hx
  simp [sqr,Real.sqrt_sq hx.1]

lemma cdf {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (unif.map Real.sqrt) (Iic r) = ENNReal.ofReal (r^2) := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  unfold unif
  rw [Measure.restrict_apply (measurableSet_Iic.preimage (by fun_prop))]
  have E : Real.sqrt ⁻¹' Iic r ∩ Icc (0 : ℝ) 1 = Icc 0 (r^2) := by
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_Iic,Real.sqrt_le_iff,mem_Icc]
    exact ⟨fun h => ⟨h.2.1,h.1.2⟩,fun h => ⟨⟨hr.1,h.2⟩,h.1,h.2.trans (pow_le_one₀ hr.1 hr.2)⟩⟩
  rw [E,Real.volume_Icc,sub_zero]

lemma angle_one : angle univ = 1 := by
  unfold angle
  rw [withDensity_const,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
    Real.volume_Ico,sub_zero,← ENNReal.ofReal_mul (by positivity),
    one_div,inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]

lemma radius {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    point unif (Metric.closedBall 0 r) = ENNReal.ofReal r := by
  have H : Complex.polarCoord.symm ⁻¹' Metric.closedBall 0 r =
      Icc (-r) r ×ˢ (univ : Set ℝ) := by
    ext x
    simp [Metric.mem_closedBall,abs_le]
  have E : Icc (-r) r ∩ Icc 0 1 = Icc 0 r := by
    ext t
    simp only [mem_inter_iff,mem_Icc]
    exact ⟨fun h => ⟨h.2.1,h.1.2⟩,fun h => ⟨⟨(neg_nonpos.mpr hr.1).trans h.1,h.2⟩,
      h.1,h.2.trans hr.2⟩⟩
  have : SFinite angle := by unfold angle; infer_instance
  unfold point unif
  rw [Measure.map_apply mp measurableSet_closedBall,H,Measure.prod_prod,angle_one,mul_one,
    Measure.restrict_apply measurableSet_Icc,E,Real.volume_Icc,sub_zero]

lemma area {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : ℂ) r) = ENNReal.ofReal (r^2 * π) := by
  rw [Complex.volume_closedBall, ENNReal.coe_nnreal_eq, NNReal.coe_real_pi,
    ENNReal.ofReal_mul (sq_nonneg r), ENNReal.ofReal_pow hr]

lemma radial_uniform :
    point unif =
      (volume.restrict disc).withDensity (fun z => ENNReal.ofReal (1/(2*π*‖z‖))) := by
  have h := law (w := fun _ => 1) (d := fun r => 1/(2*π*r)) measurable_const
    (by fun_prop) (by intros; norm_num) (by intro r hr; field_simp)
  simp only [ENNReal.ofReal_one,show (fun _ : ℝ => (1 : ℝ≥0∞)) = 1 from rfl,withDensity_one] at h
  exact h

lemma area_uniform :
    point (unif.map Real.sqrt) =
      (volume.restrict disc).withDensity (fun _ => ENNReal.ofReal (1 / π)) := by
  rw [sqrtLaw]
  exact law (w := fun r => 2*r) (d := fun _ => 1/π) (by fun_prop) measurable_const
    (by intro r hr; positivity) (by intro r hr; field_simp)

/-- x.ana.density.disc.solution. The product in point encodes independence. -/
theorem disc_solution :
    point unif (Metric.closedBall 0 (1/2)) = ENNReal.ofReal (1/2) ∧
    volume (Metric.closedBall (0 : ℂ) (1/2)) = ENNReal.ofReal (π/4) ∧
    volume disc = ENNReal.ofReal π ∧
    volume (Metric.closedBall (0 : ℂ) (1/2)) = ENNReal.ofReal (1/4) * volume disc ∧
    point unif =
      (volume.restrict disc).withDensity (fun z => ENNReal.ofReal (1/(2*π*‖z‖))) ∧
    unif.map Real.sqrt = unif.withDensity (fun r => ENNReal.ofReal (2*r)) ∧
    (∀ r ∈ Icc (0 : ℝ) 1, (unif.map Real.sqrt) (Iic r) = ENNReal.ofReal (r^2)) ∧
    point (unif.map Real.sqrt) =
      (volume.restrict disc).withDensity (fun _ => ENNReal.ofReal (1 / π)) := by
  refine ⟨radius (by norm_num),?_,?_,?_,radial_uniform,sqrtLaw,fun _ => cdf,area_uniform⟩
  · rw [area (by norm_num)]
    congr 1
    ring
  · unfold disc
    rw [area zero_le_one]
    norm_num

  · unfold disc
    rw [area (by norm_num),area zero_le_one, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring

end Arche.Lessons.Astra.AnaDensityAnalysis3.Disc


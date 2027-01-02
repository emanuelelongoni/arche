import Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Kernel
import Arche.Lessons.Distributions.Fundamental

namespace Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Green
noncomputable section

open Set Metric MeasureTheory Filter
open Arche.Lessons.Potential
open Arche.Lessons.Potential.Energy hiding ker
open Arche.Lessons.Potential.Capacity
open scoped Classical Topology ENNReal
open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Shared
open Arche.Lessons.Pde.MeanValue
open Arche.Lessons.Potential.Subharmonic
variable {K A U : Set X} {μ ν : Measure ℂ} {M N r R : ℝ} {a x : X}

open Arche.Lessons.Astra.AnaPotentialHeatAndGrids1 Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Kernel
open Arche.Lessons.Distributions Arche.Lessons.Distributions.Spheres
open scoped ContDiff
variable {f g χ : X → ℝ}

lemma cutoff (hK : IsCompact K) (o : IsOpen U) (s : K ⊆ U) :
    ∃ χ : X → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ x ∈ K, χ =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨r,p,sub⟩ := hK.exists_cthickening_subset_open o s
  obtain ⟨χ,h,_,e,a⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_thickening isClosed_cthickening (cthickening_subset_thickening' p (half_lt_self p) K)
  have st : tsupport χ ⊆ cthickening r K := by
    rw [tsupport,e]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  refine ⟨χ,h,hK.cthickening.of_isClosed_subset (isClosed_tsupport χ) st,st.trans sub,
    fun x hx => ?_⟩
  filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening (half_pos p) K hx)]
    with y hy using (a y).mp (thickening_subset_cthickening _ _ hy)

lemma constant_lap (h : χ =ᶠ[𝓝 x] fun _ => 1) : x ∉ tsupport (lapR χ) := by
  apply notMem_tsupport_iff_eventuallyEq.mpr
  filter_upwards [h.eventuallyEq_nhds] with z hz
  change lapR χ z = 0
  apply Finset.sum_eq_zero
  intro i _
  have e : D χ i =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hz.eventuallyEq_nhds] with y hy
    rw [D,hy.fderiv_eq]
    simp
  rw [D,e.fderiv_eq]
  simp

lemma lap_support (χ : X → ℝ) : tsupport (lapR χ) ⊆ tsupport χ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra n
  apply hx
  apply Finset.sum_eq_zero
  intro i _
  have ne : x ∉ tsupport (D χ i) := fun h => n (tsupport_fderiv_apply_subset ℝ _ h)
  rw [D,fderiv_of_notMem_tsupport ℝ ne]
  rfl

lemma product_int (o : IsOpen U) (cf : ContinuousOn f U) (cg : Continuous g)
    (k : HasCompactSupport g) (s : tsupport g ⊆ U) : Integrable fun x => f x * g x :=
  ((cf.mul cg.continuousOn).continuous_of_tsupport_subset o
    (tsupport_mul_subset_right.trans s)).integrable_of_hasCompactSupport k.mul_left

lemma by_parts (o : IsOpen U) (hf : ∀ x ∈ U, ContDiffAt ℝ 1 f x)
    (cg : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (s : tsupport g ⊆ U) (i : Fin 2) :
    ∫ x, f x * D g i x = -∫ x, D f i x * g x := by
  have cf : ContinuousOn f U := fun _ h => (hf _ h).continuousAt.continuousWithinAt
  have cd : ContinuousOn (D f i) U := fun _ h =>
    (((hf _ h).fderiv_right (m := 0) (by decide)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := e i) (f := f) (g := g)
    (product_int o cd cg.continuous k s)
    (product_int o cf (D_smooth cg i).continuous (k.fderiv_apply ℝ _)
      ((tsupport_fderiv_apply_subset ℝ _).trans s))
    (product_int o cf cg.continuous k s)
    (fun x hx => (hf _ (s hx)).differentiableAt one_ne_zero)
    (fun x _ => cg.differentiable (by simp) x)

/-- Twice integrating by parts only requires smoothness on the open
set containing the support of the test function. -/
theorem harmonic_zero (o : IsOpen U) (hf : Harm U f)
    (c : ContDiff ℝ ∞ χ) (k : HasCompactSupport χ) (s : tsupport χ ⊆ U) :
    ∫ x, f x * lapR χ x = 0 := by
  have d (i : Fin 2) (x) (hx : x ∈ U) : ContDiffAt ℝ 1 (D f i) x :=
    ((hf x hx).1.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
  have idd (i : Fin 2) : ContinuousOn (D (D f i) i) U := fun x hx =>
    (((d i x hx).fderiv_right (m := 0) (by decide)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have each (i : Fin 2) : ∫ x, f x * D (D χ i) i x = ∫ x, D (D f i) i x * χ x := by
    rw [by_parts o (fun x hx => (hf x hx).1.of_le (by decide)) (D_smooth c i)
      (k.fderiv_apply ℝ _) ((tsupport_fderiv_apply_subset ℝ _).trans s) i,
      by_parts o (d i) c k s i,neg_neg]
  simp_rw [lapR,Finset.mul_sum]
  have cf : ContinuousOn f U := fun x hx => (hf x hx).1.continuousAt.continuousWithinAt
  rw [integral_finsetSum _ (fun i _ => product_int o cf (D_smooth (D_smooth c i) i).continuous
    ((k.fderiv_apply ℝ _).fderiv_apply ℝ _)
    ((tsupport_fderiv_apply_subset ℝ _).trans ((tsupport_fderiv_apply_subset ℝ _).trans s)))]
  simp_rw [each]
  rw [← integral_finsetSum _ (fun i _ => product_int o (idd i) c.continuous k s)]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  rw [← Finset.sum_mul,Pi.zero_apply]
  by_cases hx : x ∈ tsupport χ
  · rw [(hf x (s hx)).2,zero_mul]
  rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

/-- The logarithmic fundamental solution at an arbitrary point with
the sign corresponding to log(1/r). -/
theorem point_charge (c : ContDiff ℝ ∞ χ) (k : HasCompactSupport χ) (z : ℂ) :
    ∫ x, charge z x * lapR χ x = -(2*Real.pi) * χ (C.symm z) := by
  let a := C.symm z
  let ψ := fun x => χ (a+x)
  have hc : ContDiff ℝ ∞ ψ := c.comp (contDiff_const.add contDiff_id)
  have hk : HasCompactSupport ψ := k.comp_homeomorph (Homeomorph.addLeft a)
  have p := Real.pi_pos
  have fund : ∫ x, (1 / (2 * Real.pi) * Real.log ‖x‖) * lapR ψ x = ψ 0 := by
    refine Radial.integral_lap (K := fun r => 1 / (2 * Real.pi) * Real.log r) hc hk
      (fun r hr => ?_) (fun ρ => ?_) ?_
    · rw [Radial.area_two]
      convert (Real.hasDerivAt_log hr.ne').const_mul (1 / (2 * Real.pi)) using 1
      norm_num
      field_simp
    · have h : Continuous fun r : ℝ => r ^ (2 - 1) * (1 / (2 * Real.pi) * Real.log r) := by
        have e : (fun r : ℝ => r ^ (2 - 1) * (1 / (2 * Real.pi) * Real.log r)) =
            fun r => 1 / (2 * Real.pi) * (r * Real.log r) := by funext r; norm_num; ring
        rw [e]
        exact continuous_const.mul Real.continuous_mul_log
      exact (h.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    · have h : Continuous fun r : ℝ => 1 / (2 * Real.pi) * (r * Real.log r) * r :=
        (continuous_const.mul Real.continuous_mul_log).mul continuous_id
      refine ((h.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).congr fun r => ?_
      ring
  have eq : χ (C.symm z) = ψ 0 := by simp [ψ,a]
  rw [← integral_add_left_eq_self _ a,eq,← fund,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have shift : lapR ψ x = lapR χ (a+x) := MaximumPrinciple.lapShift χ a x
  rw [shift,charge,show C.symm z = a from rfl,add_sub_cancel_left]
  field_simp

/-- Step 7. The support of the Laplacian stays away from the charges.
Thus a single continuous truncation suffices for Fubini, and the total
charge would have to vanish if the proposed extension existed. -/
theorem obstruction [IsFiniteMeasure ν] (hK : IsCompact K) (o : IsOpen U) (s : K ⊆ U)
    (hν : OnSet (car K) ν) (m : 0 < ν.real univ) (hf : Harm U f)
    (eq : EqOn f (potential ν) (U \ K)) : False := by
  obtain ⟨χ,c,k,su,one⟩ := cutoff hK o s
  let A := tsupport (lapR χ)
  have ca : IsCompact A := k.isCompact.of_isClosed_subset (isClosed_tsupport _) (lap_support _)
  have outs : A ⊆ Kᶜ := fun x hx hk => constant_lap (one x hk) hx
  obtain ⟨M,sep⟩ := separated ca hK.isClosed outs
  have iv : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr
    ca.measure_lt_top.ne
  have ct : Continuous (fun p : X × ℂ => tr M p.1 p.2 * lapR χ p.1) :=
    (tr_cont M).mul ((lapR_continuous c).comp continuous_fst)
  have i := int_prod (η := volume.restrict A) ca (car_comp hK) (ae_restrict_mem ca.measurableSet)
    (lives hν) ct
  have e : (0:ℝ) = ν.real univ * -(2*Real.pi) := by
    calc
      _ = ∫ x, f x * lapR χ x := (harmonic_zero o hf c k su).symm
      _ = ∫ x in A, f x * lapR χ x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
          mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hx))).symm
      _ = ∫ x in A, ∫ z, tr M x z * lapR χ x ∂ν := by
        apply setIntegral_congr_fun ca.measurableSet
        intro x hx
        have h : x ∈ U \ K := ⟨su (lap_support χ hx),outs hx⟩
        dsimp only
        rw [eq h,← pot_eq hν x (sep x hx),pot,integral_mul_const]
      _ = ∫ z, ∫ x in A, tr M x z * lapR χ x ∂volume ∂ν := integral_integral_swap i
      _ = ∫ _z, -(2*Real.pi) ∂ν := by
        apply integral_congr_ae
        filter_upwards [carried hν] with z hz
        calc
          _ = ∫ x in A, charge z x * lapR χ x := by
            refine setIntegral_congr_fun ca.measurableSet fun x hx => ?_
            rw [tr_exact (sep x hx _ hz)]
          _ = ∫ x, charge z x * lapR χ x :=
            setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
              mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hx))
          _ = _ := by rw [point_charge c k,(one _ hz).self_of_nhds,mul_one]
      _ = _ := by rw [integral_const,smul_eq_mul]
  exact (mul_ne_zero m.ne' (neg_ne_zero.mpr (by positivity))) e.symm

end
end Arche.Lessons.Astra.AnaPotentialHeatAndGrids1.Green

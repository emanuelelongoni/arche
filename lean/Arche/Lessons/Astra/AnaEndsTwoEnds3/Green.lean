import Arche.Lessons.Astra.AnaEndsTwoEnds3.Kernel

/-! # The hanging chain, inverse and one-sided differentiation -/

noncomputable section
namespace Arche.Lessons.Astra.AnaEndsTwoEnds3.Green

open Set Filter Topology MeasureTheory Shared Kernel

open Arche.Lessons.HilbertSpaces.KernelOperator
open scoped ComplexConjugate InnerProductSpace Real

def L (x : ℝ) : ℂ := ↑(Real.log x)
def U (f : Fn) := value μ G f
def W (f : Fn) : Fn := fun x ↦ -(∫ s in (0:ℝ)..x, f s)

lemma ml : MemLp L 2 μ := by
  have m : Measurable L := by unfold L; fun_prop
  rw [memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable]
  simpa [L,Real.norm_eq_abs] using log_sq.1

lemma maj (x : ℝ) (hx : x ∈ K) : ∀ᵐ s ∂μ, ‖G (x,s)‖ ≤ ‖L s‖ := by
  filter_upwards [aeJ] with s hs
  have a := hs.1.trans_le (le_max_right x s)
  have b := max_le hx.2 hs.2
  simp only [G,L,Complex.norm_real,norm_neg,Real.norm_eq_abs,
    abs_of_nonpos (Real.log_nonpos a.le b),abs_of_nonpos (Real.log_nonpos hs.1.le hs.2)]
  exact neg_le_neg (Real.log_le_log hs.1 (le_max_right _ _))

lemma row (x : ℝ) (hx : x ∈ K) : MemLp (fun s ↦ G (x,s)) 2 μ :=
  ml.mono (show Measurable (fun s ↦ G (x,s)) by unfold G; fun_prop).aestronglyMeasurable
    (maj x hx)

lemma U_congr {f g : Fn} (h : f =ᵐ[μ] g) : U f = U g := by
  funext x
  refine integral_congr_ae ?_
  filter_upwards [h] with t he
  rw [he]

lemma contU {f : Fn} (hf : MemLp f 2 μ) : ContinuousOn (U f) K := by
  refine continuousOn_of_dominated (μ := μ) (F := fun x s ↦ G (x,s) * f s)
    (bound := fun s ↦ ‖L s‖ * ‖f s‖) (fun x hx ↦
      (row x hx).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    (ml.norm.integrable_mul hf.norm) ?_
  · intro x hx
    filter_upwards [maj x hx] with s h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
  filter_upwards [aeJ] with s hs
  have a : Continuous (fun x : ℝ ↦ Real.log (max x s)) :=
    (continuous_id'.max continuous_const).log fun x ↦ (hs.1.trans_le (le_max_right x s)).ne'
  exact ((Complex.continuous_ofReal.comp a.neg).mul continuous_const).continuousOn

lemma bounded {f : Fn} (h : ContinuousOn f K) : BoundedEnd f := by
  obtain ⟨C,c⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  refine ⟨C,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with x hx
  exact c x (Ioc_subset_Icc_self hx)

lemma mem {f : Fn} (h : ContinuousOn f K) : MemLp f 2 μ := by
  obtain ⟨C,c⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact MemLp.of_bound (h.aestronglyMeasurable measurableSet_Icc) C
    (aeJ.mono fun x hx ↦ c x (Ioc_subset_Icc_self hx))

@[simp] lemma upper (f : Fn) : U f 1 = 0 := by
  change (∫ t, _ ∂μ) = 0
  refine integral_eq_zero_of_ae ?_
  filter_upwards [aeJ] with s hs
  simp [G, max_eq_left hs.2]

lemma partial_bound {f : Fn} (hf : MemLp f 2 μ) {x : ℝ} (hx : x ∈ J) :
    ‖∫ s in (0:ℝ)..x, f s‖ ≤ √x * ‖hf.toLp f‖ := by
  let g := (Ioc (0:ℝ) x).indicator (fun _ ↦ (1:ℂ))
  have hg : MemLp g 2 μ := (memLp_const (1:ℂ)).indicator measurableSet_Ioc.nullMeasurableSet
  have sub : Ioc (0:ℝ) x ⊆ K := fun _ h ↦ ⟨h.1.le, h.2.trans hx.2⟩
  have n : ‖hg.toLp g‖ = √x := by
    rw [← Real.sqrt_sq (norm_nonneg (hg.toLp g)), norm_sq hg]
    have eq : (fun t ↦ ‖g t‖^2) = (Ioc (0:ℝ) x).indicator (fun _ ↦ (1:ℝ)) := by
      ext t
      by_cases h : t ∈ Ioc (0:ℝ) x <;> simp [g,indicator,h]
    rw [eq,integral_indicator measurableSet_Ioc,μ, Measure.restrict_restrict_of_subset sub,
      setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hx.1.le, smul_eq_mul, mul_one]
  have e : ⟪hg.toLp g,hf.toLp f⟫_ℂ = ∫ s in (0:ℝ)..x, f s := by
    rw [intervalIntegral.integral_of_le hx.1.le, L2.inner_def,
      ← Measure.restrict_restrict_of_subset sub, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp,hf.coeFn_toLp] with t a b
    by_cases h : t ∈ Ioc (0:ℝ) x <;> simp [a,b,g,h,RCLike.inner_apply]
  rw [← e,← n]
  exact norm_inner_le_norm _ _


lemma interval {f : Fn} (hf : Integrable f μ) {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) :
    IntervalIntegrable f volume a b :=
  ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hf).mono_set (by
    rw [uIcc_of_le (zero_le_one' ℝ)]
    exact (convex_Icc 0 1).ordConnected.uIcc_subset ha hb)

lemma formula {f : Fn} (hf : MemLp f 2 μ) {x : ℝ} (hx : x ∈ J) :
    U f x = -L x * (∫ s in (0:ℝ)..x, f s) - ∫ s in x..1, L s * f s := by
  have h := Ioc_subset_Icc_self hx
  have i : Integrable (fun t ↦ G (x,t) * f t) μ := (row x h).integrable_mul hf
  unfold U value μ K
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (interval i ⟨le_rfl,zero_le_one⟩ h) (interval i h ⟨zero_le_one,le_rfl⟩),
    sub_eq_add_neg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  congr 1
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hx.1.le] at hs
    simp [G,L,max_eq_left hs.2]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hx.2] at hs
  simp [G,L,max_eq_right hs.1]

lemma inverse {f : Fn} (hf : MemLp f 2 μ) (hc : ContinuousOn f J) (x : ℝ) (hx : x ∈ J) :
    HasDerivWithinAt (U f) (W f x / (x : ℂ)) J x ∧
    HasDerivWithinAt (W f) (-f x) J x := by
  have h := Ioc_subset_Icc_self hx
  have hm : MeasurableSet J := measurableSet_Ioc
  have : TendstoIxxClass Ioc (𝓟 J) (𝓟 J) :=
    tendstoIxxClass_principal.mpr fun _ hy _ hz ↦ Ioc_subset_Icc_self.trans
      ((convex_Ioc (𝕜 := ℝ) 0 1).ordConnected.out hy hz)
  have : intervalIntegral.FTCFilter x (𝓝[J] x) (𝓝[J] x) :=
    { toTendstoIxxClass := tendstoIxxClass_inf
      pure_le := pure_le_nhdsWithin hx
      le_nhds := inf_le_left
      meas_gen := hm.nhdsWithin_isMeasurablyGenerated _ }
  have d := intervalIntegral.integral_hasDerivWithinAt_right
    (interval (hf.integrable (by norm_num)) ⟨le_rfl,zero_le_one⟩ h) (s := J)
    (hc.stronglyMeasurableAtFilter_nhdsWithin hm x) (hc x hx)
  have lc : ContinuousOn (fun s ↦ L s * f s) J :=
    (Complex.continuous_ofReal.comp_continuousOn
      ((continuous_id'.continuousOn (s := J)).log (fun y hy ↦ hy.1.ne'))).mul hc
  have i : Integrable (fun s ↦ L s * f s) μ := ml.integrable_mul hf
  have r := intervalIntegral.integral_hasDerivWithinAt_left
    (interval i h ⟨zero_le_one,le_rfl⟩) (s := J)
    (lc.stronglyMeasurableAtFilter_nhdsWithin hm x) (lc x hx)
  have l : HasDerivWithinAt L (↑(x⁻¹)) J x :=
    (Real.hasDerivAt_log hx.1.ne').ofReal_comp.hasDerivWithinAt
  refine ⟨?_,d.neg⟩
  have q := ((l.neg.mul d).sub r).congr (fun _ hy ↦ formula hf hy) (formula hf hx)
  convert q using 1
  simp only [W,Complex.ofReal_inv, div_eq_mul_inv,Pi.neg_apply]
  ring

end Arche.Lessons.Astra.AnaEndsTwoEnds3.Green

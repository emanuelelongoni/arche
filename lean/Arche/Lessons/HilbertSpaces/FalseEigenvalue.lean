import Mathlib

noncomputable section
open Filter Topology Submodule
open scoped InnerProductSpace
namespace Arche.Lessons.HilbertSpaces.FalseEigenvalue

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

open MeasureTheory
open scoped ComplexConjugate
local notation "μ" => (volume.restrict (Set.Icc (0 : ℝ) 1))
local notation "E" => Lp ℂ 2 μ

private theorem product (f : E) : MemLp (fun t : ℝ => (t : ℂ) * f t) 2 μ := by
  apply (Lp.memLp f).of_le_mul (c := 1)
  · exact Complex.continuous_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)

private def A (f : E) : E := (product f).toLp _

private theorem evalA (f : E) : ⇑(A f) =ᵐ[μ] fun t : ℝ => (t : ℂ) * f t :=
  (product f).coeFn_toLp

private def L : E →ₗ[ℂ] E where
  toFun := A
  map_add' f g := by
    apply Lp.ext
    filter_upwards [evalA (f+g),Lp.coeFn_add f g,Lp.coeFn_add (A f) (A g),evalA f,evalA g]
      with t h i j k l
    simp only [h,i,j,Pi.add_apply,k,l,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [evalA (c • f),Lp.coeFn_smul c f,Lp.coeFn_smul c (A f),evalA f]
      with t h i j k
    simp [h,i,j,k,mul_left_comm]

private theorem bound (f : E) : ‖L f‖ ≤ 1 * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  change ∀ᵐ t ∂μ, ‖A f t‖ ≤ 1 * ‖f t‖
  filter_upwards [evalA f, ae_restrict_mem measurableSet_Icc] with t h ht
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)

def T : E →L[ℂ] E := L.mkContinuous 1 bound

private theorem evalT (f : E) : ⇑(T f) =ᵐ[μ] fun t : ℝ => (t : ℂ) * f t := evalA f

/-- ana.hilbert.false-eigenvalue.witness. Multiplication by the coordinate. -/
theorem witness : ‖T‖ ≤ 1 ∧ (∀ f g : E, ⟪T f,g⟫_ℂ = ⟪f,T g⟫_ℂ) ∧
    ∀ (z : ℂ) (f : E), T f = z • f → f = 0 := by
  refine ⟨T.opNorm_le_bound zero_le_one bound,?_,?_⟩
  · intro f g
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [evalT f,evalT g] with t h k
    simp [h,k,RCLike.inner_apply]
    ring
  · intro z f e
    apply Lp.ext
    have h := evalT f
    rw [e] at h
    filter_upwards [h,Lp.coeFn_smul z f,Measure.ae_ne μ z.re,Lp.coeFn_zero ℂ 2 μ] with t ht hs hn hz
    rw [hz]
    change f t = 0
    have ne : (t : ℂ) ≠ z := fun eq => hn (congrArg Complex.re eq)
    exact (mul_eq_zero.mp ((sub_mul (t : ℂ) z (f t)).trans
      (sub_eq_zero.mpr (ht.symm.trans hs)))).resolve_left (sub_ne_zero.mpr ne)

/-- ana.hilbert.false-eigenvalue.witness, normalized short-interval functions. -/
theorem approximate (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (ε : ℝ) (he : 0 < ε) :
    ∃ f : E, ‖f‖ = 1 ∧ ‖T f - (r : ℂ) • f‖ < ε := by
  let s := Set.Icc (max 0 (r-ε/2)) (min 1 (r+ε/2))
  have hs : MeasurableSet s := measurableSet_Icc
  have sub : s ⊆ Set.Icc (0 : ℝ) 1 := fun t ht =>
    ⟨le_trans (le_max_left ..) ht.1, le_trans ht.2 (min_le_left ..)⟩
  have pos : μ s ≠ 0 := by
    rw [Measure.restrict_apply hs, Set.inter_eq_self_of_subset_left sub, Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt (lt_min (by norm_num)
      (by linarith [hr.1])) (lt_min (by linarith [hr.2]) (by linarith))))).ne'
  have fin : μ s ≠ ⊤ := measure_ne_top _ _
  let g : E := indicatorConstLp 2 hs fin (1 : ℂ)
  have hg : g ≠ 0 := by
    apply norm_pos_iff.mp
    unfold g
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    exact mul_pos (by simp) (Real.rpow_pos_of_pos (ENNReal.toReal_pos pos fin) _)
  let c := (‖g‖ : ℂ)⁻¹
  let f := c • g
  have hf : ‖f‖ = 1 := norm_smul_inv_norm hg
  refine ⟨f,hf,lt_of_le_of_lt (b := ε/2 * ‖f‖) ?_ (by rw [hf]; linarith)⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have eg : ⇑g =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  filter_upwards [Lp.coeFn_sub (T f) ((r : ℂ) • f),evalT f,Lp.coeFn_smul (r : ℂ) f,
    Lp.coeFn_smul c g,eg] with t a b d e k
  rw [a,Pi.sub_apply,b,d,Pi.smul_apply,smul_eq_mul,← sub_mul,norm_mul]
  by_cases ht : t ∈ s
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    exact ⟨by linarith [(max_le_iff.mp ht.1).2],by linarith [(le_min_iff.mp ht.2).2]⟩
  · have z : f t = 0 := by rw [show f = c • g from rfl,e,Pi.smul_apply,k,Set.indicator_of_notMem ht,smul_zero]
    simp [z]

/-- ana.hilbert.false-eigenvalue.witness, the entire spectrum. -/
theorem spec : spectrum ℂ T = Complex.ofReal '' Set.Icc (0 : ℝ) 1 := by
  ext z
  rw [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one]
  let D : E →L[ℂ] E := z • 1 - T
  have ev (f : E) : D f = z • f - T f := rfl
  constructor
  · intro hn
    by_contra h
    apply hn
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    change Function.Bijective D
    have ne (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : z - (t : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun e => h ⟨t,ht,e.symm⟩
    refine ⟨(injective_iff_map_eq_zero D).mpr (fun f e => witness.2.2 z f
      (sub_eq_zero.mp ((ev f).symm.trans e)).symm),fun f => ?_⟩
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuous_const.sub Complex.continuous_ofReal).continuousOn.inv₀ ne)
    have m : MemLp (fun t : ℝ => (z - (t : ℂ))⁻¹ * f t) 2 μ := by
      apply (Lp.memLp f).of_le_mul (c := C)
      · exact (measurable_const.sub Complex.continuous_ofReal.measurable).inv
          |>.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg _)
    let g := m.toLp _
    refine ⟨g,?_⟩
    rw [ev]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (z • g) (T g),Lp.coeFn_smul z g,evalT g,
      m.coeFn_toLp,ae_restrict_mem measurableSet_Icc] with t a b d e ht
    rw [a,Pi.sub_apply,b,Pi.smul_apply,smul_eq_mul,d,← sub_mul]
    change (z - (t : ℂ)) * (m.toLp _ t) = _
    rw [e,mul_inv_cancel_left₀ (ne t ht)]
  · rintro ⟨r,hr,rfl⟩ ⟨U,hU⟩
    let V : E →L[ℂ] E := ↑U⁻¹
    obtain ⟨f,hf,b⟩ := approximate r hr (1/(‖V‖+1)) (by positivity)
    rw [norm_sub_rev,lt_div_iff₀ (by positivity)] at b
    have eq : V ((r : ℂ) • f - T f) = f := by
      change V (((r : ℂ) • (1 : E →L[ℂ] E) - T) f) = f
      rw [← hU]
      exact DFunLike.congr_fun U.inv_mul f
    have le := V.le_opNorm ((r : ℂ) • f - T f)
    rw [eq,hf] at le
    nlinarith [norm_nonneg ((r : ℂ) • f - T f)]

/-- ana.hilbert.false-eigenvalue.witness, including nontriviality and the spectrum. -/
theorem counterexample : Nontrivial E ∧ T ≠ 0 ∧ ‖T‖ ≤ 1 ∧
    (∀ f g : E, ⟪T f,g⟫_ℂ = ⟪f,T g⟫_ℂ) ∧
    (∀ (z : ℂ) (f : E), T f = z • f → f = 0) ∧
    spectrum ℂ T = Complex.ofReal '' Set.Icc (0 : ℝ) 1 ∧
    ∀ z ∈ spectrum ℂ T, ∀ ε : ℝ, 0 < ε → ∃ f : E, ‖f‖ = 1 ∧ ‖T f - z • f‖ < ε := by
  obtain ⟨f,hf,_⟩ := approximate 0 (by simp) 1 zero_lt_one
  have ne : f ≠ 0 := norm_ne_zero_iff.mp (by rw [hf]; norm_num)
  refine ⟨⟨f,0,ne⟩,fun h => ne (witness.2.2 0 f (by rw [h]; simp)),
    witness.1,witness.2.1,witness.2.2,spec,?_⟩
  rw [spec]
  rintro _ ⟨r,hr,rfl⟩
  exact approximate r hr

end Arche.Lessons.HilbertSpaces.FalseEigenvalue

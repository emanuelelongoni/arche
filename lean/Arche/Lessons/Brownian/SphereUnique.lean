import Arche.Lessons.Pde.MeanValue
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! There is only one probability measure on the unit sphere of `ℝⁿ` that is invariant under all
rotations: the normalised surface measure. This is used in Step 1 of
`prob.brownian.dirichlet.proof`. -/

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal Pointwise BoundedContinuousFunction RealInnerProductSpace

namespace Arche.Lessons.Brownian.SphereUnique
open Arche.Lessons.Pde.MeanValue (E S σ)

variable {n : ℕ}

/-- The rotations act transitively on the points with a given norm. -/
theorem exists_rotation {x y : E n} (h : ‖x‖ = ‖y‖) : ∃ L : E n ≃ₗᵢ[ℝ] E n, L x = y :=
  ⟨(ℝ ∙ (x - y))ᗮ.reflection, Submodule.reflection_sub h⟩

/-- `max(0, ε - |x - y|)`. -/
noncomputable def kernel (ε : ℝ) (x y : E n) : ℝ := max 0 (ε - ‖x - y‖)

theorem continuous_kernel (ε : ℝ) : Continuous fun p : E n × E n => kernel ε p.1 p.2 := by
  unfold kernel; fun_prop

theorem continuous_kernel' (ε : ℝ) (x : E n) : Continuous (kernel ε x) := by
  unfold kernel; fun_prop

theorem kernel_nonneg (ε : ℝ) (x y : E n) : 0 ≤ kernel ε x y := le_max_left _ _

theorem kernel_bound {ε : ℝ} (hε : 0 < ε) (x y : E n) : ‖kernel ε x y‖ ≤ ε := by
  rw [kernel, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le hε.le (by linarith [norm_nonneg (x - y)])

variable {μ ν : Measure (E n)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem integrable_kernel {ε : ℝ} (hε : 0 < ε) (x : E n) : Integrable (kernel ε x) μ :=
  .of_bound (continuous_kernel' ε x).aestronglyMeasurable ε
    (ae_of_all _ (kernel_bound hε x))

omit [IsProbabilityMeasure μ] in
/-- For an invariant measure the mean of the kernel is the same for all `x` with `|x| = 1`. -/
theorem mean_kernel (iμ : ∀ L : E n ≃ₗᵢ[ℝ] E n, μ.map L = μ) (ε : ℝ) {x y : E n} (hx : ‖x‖ = 1)
    (hy : ‖y‖ = 1) : ∫ z, kernel ε x z ∂μ = ∫ z, kernel ε y z ∂μ := by
  obtain ⟨L, rfl⟩ := exists_rotation (hx.trans hy.symm)
  conv_rhs => rw [← iμ L]
  rw [integral_map L.continuous.aemeasurable
    (continuous_kernel' ε (L x)).aestronglyMeasurable]
  simp only [kernel, ← map_sub, L.norm_map]

theorem mean_pos (sμ : ∀ᵐ x ∂μ, ‖x‖ = 1) (iμ : ∀ L : E n ≃ₗᵢ[ℝ] E n, μ.map L = μ) {ε : ℝ}
    (hε : 0 < ε) {x : E n} (hx : ‖x‖ = 1) : 0 < ∫ z, kernel ε x z ∂μ := by
  have h1 : μ {x | ‖x‖ = 1} ≠ 0 := by
    rw [(prob_compl_eq_zero_iff (isClosed_eq continuous_norm continuous_const).measurableSet).1 sμ]
    exact one_ne_zero
  obtain ⟨y, hy, h2⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure h1
  rw [mean_kernel iμ ε hx hy, integral_pos_iff_support_of_nonneg (kernel_nonneg ε y)
    (integrable_kernel hε y)]
  refine (h2 _ (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds y hε))).trans_le (measure_mono fun z hz => ?_)
  rw [mem_ball, dist_comm, dist_eq_norm] at hz
  exact (lt_max_of_lt_right (sub_pos.2 hz)).ne'

/-- Two probability measures on the unit sphere that are invariant under all rotations are equal. -/
theorem unique (sμ : ∀ᵐ x ∂μ, ‖x‖ = 1) (sν : ∀ᵐ x ∂ν, ‖x‖ = 1)
    (iμ : ∀ L : E n ≃ₗᵢ[ℝ] E n, μ.map L = μ) (iν : ∀ L : E n ≃ₗᵢ[ℝ] E n, ν.map L = ν) : μ = ν := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  obtain ⟨e, he⟩ := sμ.exists
  have fi (ρ : Measure (E n)) [IsFiniteMeasure ρ] : Integrable f ρ := f.integrable ρ
  -- the difference is at most `δ` for each `δ > 0`
  refine eq_of_abs_sub_le_all fun δ hδ => ?_
  obtain ⟨ε, hε, hu⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_sphere (0 : E n) 1)
    |>.uniformContinuousOn_of_continuous f.continuous.continuousOn) δ hδ
  let K := kernel (n := n) ε
  let a := ∫ z, K e z ∂μ
  have ha : 0 < a := mean_pos sμ iμ hε he
  have mK : AEStronglyMeasurable (fun p : E n × E n => K p.1 p.2) (μ.prod ν) :=
    (continuous_kernel ε).aestronglyMeasurable
  have iK : Integrable (fun p : E n × E n => K p.1 p.2) (μ.prod ν) :=
    .of_bound mK ε (ae_of_all _ fun p => kernel_bound hε _ _)
  have i1 : Integrable (fun p : E n × E n => f p.1 * K p.1 p.2) (μ.prod ν) :=
    iK.bdd_mul (f.continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p => f.norm_coe_le_norm _)
  have i2 : Integrable (fun p : E n × E n => f p.2 * K p.1 p.2) (μ.prod ν) :=
    iK.bdd_mul (f.continuous.comp continuous_snd).aestronglyMeasurable
      (ae_of_all _ fun p => f.norm_coe_le_norm _)
  have sym (x y : E n) : K x y = K y x := by simp only [K, kernel, norm_sub_rev]
  have m1 : ∀ᵐ x ∂μ, ∫ y, K x y ∂ν = ∫ y, K e y ∂ν := by
    filter_upwards [sμ] with x hx using mean_kernel iν ε hx he
  have m2 : ∀ᵐ y ∂ν, ∫ x, K x y ∂μ = a := by
    filter_upwards [sν] with y hy
    simp_rw [sym _ y]
    exact mean_kernel iμ ε hy he
  -- both constants are the double integral of the kernel
  have ab : ∫ y, K e y ∂ν = a := by
    have h1 := integral_prod _ iK
    have h2 := integral_prod_symm _ iK
    rw [integral_congr_ae m1, integral_const] at h1
    rw [integral_congr_ae m2, integral_const] at h2
    simpa using h1.symm.trans h2
  have e1 : ∫ p, f p.1 * K p.1 p.2 ∂μ.prod ν = (∫ x, f x ∂μ) * a := by
    rw [integral_prod _ i1, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [m1] with x hx
    simp only [integral_const_mul, hx, ab]
  have e2 : ∫ p, f p.2 * K p.1 p.2 ∂μ.prod ν = (∫ x, f x ∂ν) * a := by
    rw [integral_prod_symm _ i2, ← integral_mul_const]
    refine integral_congr_ae ?_
    filter_upwards [m2] with y hy
    simp only [integral_const_mul, hy]
  have e3 : ∫ p, K p.1 p.2 ∂μ.prod ν = a := by
    rw [integral_prod _ iK, integral_congr_ae m1, integral_const, ab]; simp
  have sp : ∀ᵐ p ∂μ.prod ν, ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 :=
    (Measure.quasiMeasurePreserving_fst.ae sμ).and (Measure.quasiMeasurePreserving_snd.ae sν)
  have key : |(∫ x, f x ∂μ) * a - (∫ x, f x ∂ν) * a| ≤ δ * a := by
    rw [← e1, ← e2, ← integral_sub i1 i2, ← e3, ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      (f := fun p : E n × E n => f p.1 * K p.1 p.2 - f p.2 * K p.1 p.2) (iK.const_mul δ) ?_
    filter_upwards [sp] with p hp
    rw [← sub_mul, norm_mul, Real.norm_eq_abs (K _ _), abs_of_nonneg (le_max_left _ _)]
    by_cases hd : dist p.1 p.2 < ε
    · refine mul_le_mul_of_nonneg_right ?_ (le_max_left _ _)
      exact (hu p.1 (by simpa using hp.1) p.2 (by simpa using hp.2) hd).le
    · have : K p.1 p.2 = 0 := max_eq_left (by rw [← dist_eq_norm]; linarith)
      simp [this]
  rw [← sub_mul, abs_mul, abs_of_pos ha] at key
  exact le_of_mul_le_mul_right key ha

/-! ### The normalised surface measure -/

/-- The normalised surface measure of the unit sphere, as a measure on `ℝⁿ`. -/
noncomputable def uniform (n : ℕ) : Measure (E n) := ((σ n univ)⁻¹ • σ n).map Subtype.val

theorem uniform_sphere : ∀ᵐ x ∂uniform n, ‖x‖ = 1 := by
  refine (ae_map_iff measurable_subtypeVal.aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet).2 (ae_of_all _ fun θ => ?_)
  simp

theorem isProbabilityMeasure_uniform (hn : 0 < n) : IsProbabilityMeasure (uniform n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).2 ⟨?_⟩
  rw [_root_.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _))
    (measure_ne_top _ _)

/-- It is invariant, since the volume is: a part `T` of the sphere has `n` times the volume of the
cone over `T`. -/
theorem uniform_rotate (L : E n ≃ₗᵢ[ℝ] E n) : (uniform n).map L = uniform n := by
  ext C hC
  have mL : Measurable L := L.continuous.measurable
  have hs (D : Set (E n)) (hD : MeasurableSet D) :
      uniform n D = (σ n univ)⁻¹ * (n * volume (Ioo (0 : ℝ) 1 • (sphere (0 : E n) 1 ∩ D))) := by
    rw [uniform, Measure.map_apply measurable_subtypeVal hD, _root_.smul_apply, smul_eq_mul,
      Measure.toSphere_apply' _ (measurable_subtypeVal hD), Subtype.image_preimage_coe]
    simp
  have hv (A : Set (E n)) : volume (L ⁻¹' A) = volume A :=
    L.measurePreserving.measure_preimage_equiv (f := L.toMeasurableEquiv) A
  rw [Measure.map_apply mL hC, hs _ (mL hC), hs _ hC, ← hv (Ioo (0 : ℝ) 1 • (sphere 0 1 ∩ C))]
  congr 3
  ext x
  simp only [Set.mem_smul, mem_inter_iff, mem_sphere, dist_zero_right, mem_preimage]
  constructor
  · rintro ⟨r, hr, y, ⟨h1, h2⟩, rfl⟩
    exact ⟨r, hr, L y, ⟨by simpa using h1, h2⟩, by simp⟩
  · rintro ⟨r, hr, y, ⟨h1, h2⟩, h3⟩
    exact ⟨r, hr, L.symm y, ⟨by simpa using h1, by simpa using h2⟩,
      L.injective (by simpa using h3)⟩

end Arche.Lessons.Brownian.SphereUnique

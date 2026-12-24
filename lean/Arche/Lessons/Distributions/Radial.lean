import Arche.Lessons.Distributions.Spheres
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
open Arche.Lessons.Pde.MeanValue (D surface S σ surfaceContinuous)
open Arche.Lessons.Distributions.Spheres
namespace Arche.Lessons.Distributions.Radial

/-!
# `∫ K(|x|) Δψ(x) dx = ψ(0)` if `K'(r) = 1/(ω_n r^{n-1})`

The computation of Step 3 of `ana.distributions.fundamental.proof`, for real `ψ` and every `n ≥ 1`.
-/

variable {n : ℕ} [NeZero n] {ψ : R n → ℝ} {K : ℝ → ℝ}

/-- `x ↦ K(|x|)` is integrable over balls if `r^{n-1} K(r)` is integrable on `(0, ρ)`. -/
lemma integrableOn_ball {ρ : ℝ} (h : IntegrableOn (fun r => r ^ (n - 1) * K r) (Ioo 0 ρ)) :
    IntegrableOn (fun x : R n => K ‖x‖) (ball 0 ρ) := by
  rw [integrableOn_fun_norm_addHaar, finrank_euclideanSpace_fin]
  exact h

lemma locallyIntegrable (h : ∀ ρ, IntegrableOn (fun r => r ^ (n - 1) * K r) (Ioo 0 ρ)) :
    LocallyIntegrable fun x : R n => K ‖x‖ := by
  refine locallyIntegrable_iff.2 fun C hC => ?_
  obtain ⟨ρ, hρ⟩ := hC.isBounded.subset_ball 0
  exact (integrableOn_ball (h ρ)).mono_set hρ

/-- The area of the unit sphere is not `0`. -/
lemma area_pos : 0 < area n := by
  rw [area, σ, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  exact mul_pos (Nat.cast_pos.2 (NeZero.pos n))
    (ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne)

/-- `∫ K(|x|) Δψ = ψ(0)`. The function `K` has the derivative `1/(ω_n r^{n-1})`, and `K(r) r^n → 0`
for `r → 0`. -/
theorem integral_lap (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hK : ∀ r, 0 < r → HasDerivAt K (1 / (area n * r ^ (n - 1))) r)
    (hi : ∀ ρ, IntegrableOn (fun r => r ^ (n - 1) * K r) (Ioo 0 ρ))
    (h0 : Tendsto (fun r => K r * r ^ n) (𝓝[>] 0) (𝓝 0)) :
    ∫ x : R n, K ‖x‖ * lapR ψ x = ψ 0 := by
  -- `ψ` is `0` for `|x| > ρ`.
  obtain ⟨ρ, hρ, hz⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x : R n, ρ < ‖x‖ → ψ x = 0 := by
    obtain ⟨ρ, hρ⟩ := hc.isCompact.isBounded.subset_closedBall 0
    refine ⟨max ρ 1, by positivity, fun x hx => image_eq_zero_of_notMem_tsupport fun H => ?_⟩
    have := hρ H
    rw [mem_closedBall_zero_iff] at this
    exact absurd (this.trans (le_max_left _ _)) (not_le.2 hx)
  have hω := area_pos (n := n)
  have cL := lapR_continuous h
  have cs : HasCompactSupport (lapR ψ) := HasCompactSupport.intro (isCompact_closedBall (0 : R n) ρ)
    fun x hx => lapR_zero hz (by simpa using hx)
  have off (r : ℝ) (hr : ρ < r) (θ : S n) : ρ < ‖r • θ.val‖ := by
    rwa [norm_smul_sphere (hρ.trans hr).le]
  have zS (r : ℝ) (hr : ρ < r) : surface (lapR ψ) r = 0 :=
    integral_eq_zero_of_ae (.of_forall fun θ => lapR_zero hz (off r hr θ))
  have zM (r : ℝ) (hr : ρ < r) : slope ψ r = 0 :=
    integral_eq_zero_of_ae (.of_forall fun θ => by
      change fderiv ℝ ψ (r • θ.val) θ.val = 0
      rw [fderiv_zero hz (off r hr θ)]; rfl)
  -- Polar coordinates: `∫ K Δψ = ∫_0^∞ K(r) A'(r) dr`.
  have I1 : Integrable fun x : R n => K ‖x‖ * lapR ψ x :=
    (locallyIntegrable hi).integrable_smul_right_of_hasCompactSupport cL cs
  have e1 : ∫ x : R n, K ‖x‖ * lapR ψ x =
      ∫ r in Ioi (0 : ℝ), K r * (r ^ (n - 1) * surface (lapR ψ) r) := by
    rw [Forms.Divergence.polar _ I1]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : 0 < r := hr
    simp only [norm_smul_sphere hr.le]
    rw [integral_const_mul, surface]; ring
  -- Partial integration.
  have cS : Continuous (surface (lapR ψ)) := surfaceContinuous _ cL
  have i1 : IntegrableOn (K * fun r => r ^ (n - 1) * surface (lapR ψ) r) (Ioi 0) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ρ + 1)).exists_bound_of_continuousOn
      cS.continuousOn
    have a : IntegrableOn (fun r => r ^ (n - 1) * K r * surface (lapR ψ) r) (Ioo 0 (ρ + 1)) :=
      (hi (ρ + 1)).mul_bdd (c := C) cS.aestronglyMeasurable.restrict
        ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun r hr => hC r ⟨hr.1.le, hr.2.le⟩))
    have b := a.of_forall_sdiff_eq_zero measurableSet_Ioi (t := Ioi 0) fun r hr => by
      rw [zS r (by by_contra! H; exact hr.2 ⟨hr.1, by linarith⟩), mul_zero]
    refine b.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]; ring
  have cM := slope_continuous h
  have kA (r : ℝ) (hr : 0 < r) : 1 / (area n * r ^ (n - 1)) * A ψ r = (area n)⁻¹ * slope ψ r := by
    rw [A_eq h hr]; field_simp
  have csM : IntegrableOn (slope ψ) (Ioi 0) := by
    have a : IntegrableOn (slope ψ) (Ioc 0 ρ) :=
      (cM.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    exact a.of_forall_sdiff_eq_zero measurableSet_Ioi fun r hr =>
      zM r (by by_contra! H; exact hr.2 ⟨hr.1, H⟩)
  have i2 : IntegrableOn ((fun r => 1 / (area n * r ^ (n - 1))) * A ψ) (Ioi 0) :=
    IntegrableOn.congr_fun (f := fun r => (area n)⁻¹ * slope ψ r) (csM.const_mul _)
      (fun r hr => (kA r hr).symm) measurableSet_Ioi
  -- There are no contributions from the ends: `|A(r)| ≤ C r^n`.
  have l0 : Tendsto (K * A ψ) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨C, hC⟩ := cs.exists_bound_of_continuous cL
    let V := (volume : Measure (R n)).real (ball 0 1)
    have bA (r : ℝ) (hr : 0 < r) : ‖A ψ r‖ ≤ C * V * r ^ n := by
      refine (norm_setIntegral_le_of_norm_le_const (measure_ball_lt_top (μ := volume))
        fun x _ => hC x).trans (le_of_eq ?_)
      rw [measureReal_def, Measure.addHaar_ball _ _ hr.le, finrank_euclideanSpace_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le n)]
      simp only [V, measureReal_def]; ring
    refine squeeze_zero_norm' (a := fun r => C * V * ‖K r * r ^ n‖) ?_
      (by simpa using (h0.norm.const_mul (C * V)))
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0 < r := hr
    rw [Pi.mul_apply, norm_mul, norm_mul, Real.norm_of_nonneg (pow_nonneg hr.le n)]
    calc _ ≤ ‖K r‖ * (C * V * r ^ n) := mul_le_mul_of_nonneg_left (bA r hr) (norm_nonneg _)
      _ = _ := by ring
  have l1 : Tendsto (K * A ψ) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ρ] with r hr
    rw [Pi.mul_apply, A_eq h (hρ.trans hr), zM r hr]; simp
  have parts := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (fun r hr => hK r hr)
    (fun r hr => A_hasDerivAt h hr) i1 i2 l0 l1
  -- `∫_0^∞ M'(r) dr = -M(0)`.
  have e2 : ∫ r in Ioi (0 : ℝ), slope ψ r = 0 - surface ψ 0 :=
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => surface_hasDerivAt h r) csM <| by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop ρ] with r hr
      exact (integral_eq_zero_of_ae (.of_forall fun θ => hz _ (off r hr θ))).symm
  have e3 : surface ψ 0 = area n * ψ 0 := by simp [surface, area]
  rw [e1, parts, setIntegral_congr_fun (s := Ioi (0 : ℝ)) measurableSet_Ioi fun r hr => kA r hr, integral_const_mul,
    e2, e3]
  field_simp
  ring

/-- The area of the unit circle is `2π`. -/
lemma area_two : area 2 = 2 * Real.pi := by
  rw [area, σ, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, measureReal_def,
    EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_pos.le]

/-- The area of the unit sphere in `ℝ³` is `4π`. -/
lemma area_three : area 3 = 4 * Real.pi := by
  rw [area, σ, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, measureReal_def,
    EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  push_cast; ring

end Arche.Lessons.Distributions.Radial

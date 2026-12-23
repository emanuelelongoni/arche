import Arche.Lessons.Distributions.Laplace
import Arche.Lessons.Distributions.SmoothingLimits
open Set Filter TopologicalSpace MeasureTheory Metric
open scoped Topology ContDiff
open Arche.Lessons.Distributions.Partial Arche.Lessons.Distributions.TestFunctions
open Arche.Lessons.Distributions.Shared Arche.Lessons.Distributions.Mollifier
open Arche.Lessons.Distributions.Smoothing Arche.Lessons.Distributions.SmoothingLimits
open Arche.Lessons.Distributions.Laplace
open Arche.Lessons.Pde.MeanValue (bump bumpSmooth bumpOff smoothMean localize meanValue)
namespace Arche.Lessons.Distributions.Weyl

variable {n : ℕ} {U : Opens (R n)}

/-! ### A test function that depends only on `|x|` -/

/-- The integral of the bump `b(x)`, which depends only on `|x|` and is `0` for `|x| ≥ 1`. -/
noncomputable def mass (n : ℕ) : ℝ := ∫ z : R n, bump 1 z

/-- `ρ(x) = b(x)/∫b`. -/
noncomputable def rho (z : R n) : ℂ := ((bump 1 z / mass n : ℝ) : ℂ)

/-- `ρ` depends only on `|x|`. -/
lemma rho_radial {x y : R n} (h : ‖x‖ = ‖y‖) : rho x = rho y := by
  simp [rho, bump, h]

lemma rho_smooth : ContDiff ℝ ∞ (rho (n := n)) :=
  Complex.ofRealCLM.contDiff.comp ((bumpSmooth 1).div_const _)

lemma rho_zero (x : R n) (hx : 1 ≤ ‖x‖) : rho x = 0 := by
  rw [rho, bumpOff one_pos x (by simpa using hx)]; simp

lemma mass_pos : 0 < mass n := by
  have hs : HasCompactSupport (bump (n := n) 1) := HasCompactSupport.intro
    (isCompact_closedBall (0 : R n) 1) fun z hz => bumpOff one_pos z fun H =>
      hz (ball_subset_closedBall H)
  exact integral_pos_of_integrable_nonneg_ne_zero (bumpSmooth 1).continuous
    ((bumpSmooth 1).continuous.integrable_of_hasCompactSupport hs)
    (fun _ => expNegInvGlue.nonneg _) (x := 0) (expNegInvGlue.pos_of_pos (by simp)).ne'

lemma rho_integral : ∫ x : R n, rho x = 1 := by
  have h : ∫ x : R n, bump 1 x / mass n = 1 := by
    rw [integral_div]; exact div_self mass_pos.ne'
  unfold rho
  rw [integral_complex_ofReal, h]; simp

lemma bump_scale (η : ℝ) (z : R n) : bump 1 (η⁻¹ • z) = bump η z := by simp [bump]

/-- `∫ b(x/η) dx = η^n ∫b`. -/
lemma integral_bump {η : ℝ} (hη : 0 < η) : ∫ y : R n, bump η y = η ^ n * mass n := by
  simp only [← bump_scale η]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume _ hη.le, finrank_euclideanSpace_fin,
    smul_eq_mul, mass]

/-- `ρ_η(x) = b(x/η)/∫ b(y/η) dy`. -/
lemma scale_rho {η : ℝ} (hη : 0 < η) (z : R n) :
    scale rho η z = ((bump η z / ∫ y : R n, bump η y : ℝ) : ℂ) := by
  have := (mass_pos (n := n)).ne'
  rw [scale, rho, bump_scale, integral_bump hη, finrank_euclideanSpace_fin]
  push_cast; field_simp

/-! ### Step 1 -/

/-- `ΔT_ε = (ΔT)_ε = 0`. -/
lemma lap_smooth {T : Distr U} (hT : lapD T = 0) {ε : ℝ} (hε : 0 < ε) {x : R n}
    (hx : x ∈ shrink U ε) : lap (smooth T rho ε) x = 0 := by
  have h := scale_small (rho_smooth (n := n)) rho_zero hε
  have two (i : Fin n) : pd i (pd i (smooth T rho ε)) x = dD i (dD i T) (h.test hx) := by
    rw [← average_eq _ h hx]
    exact (pd_congr (shrink U ε).isOpen (pd_average T h i) i hx).trans (pd_average _ h i hx)
  have : lapD T (h.test hx) = 0 := by rw [hT]; rfl
  rw [← this, lap, lapD, Distr.sum_apply]
  exact Finset.sum_congr rfl fun i _ => two i

variable [NeZero n]

/-- The average of a harmonic function with `ρ_η` is its value at the centre, because `ρ` depends
only on `|x|` and the means over spheres are the value at the centre. -/
theorem average_harmonic {V : Opens (R n)} {u : R n → ℂ} (hu : ContDiffOn ℝ ∞ u V)
    (hl : ∀ x ∈ V, lap u x = 0) {η : ℝ} (hη : 0 < η) {x : R n} (hx : closedBall x η ⊆ (V : Set (R n))) :
    ∫ z in V, u z * scale rho η (x - z) = u x := by
  have := FiniteDimensional.proper_real (R n)
  have hxV : x ∈ V := hx (mem_closedBall_self hη.le)
  have off (z : R n) (hz : z ∉ closedBall x η) : scale rho η (x - z) = 0 :=
    scale_zero rho_zero hη (by
      rw [mem_closedBall, dist_comm, dist_eq_norm, not_le] at hz; exact hz.le)
  have hi : IntegrableOn (fun z => u z * scale rho η (x - z)) V := by
    have hc : ContinuousOn (fun z => u z * scale rho η (x - z)) (closedBall x η) :=
      (hu.continuousOn.mono hx).mul ((scale_smooth rho_smooth η).continuous.comp
        (continuous_const.sub continuous_id)).continuousOn
    exact ((hc.integrableOn_compact (isCompact_closedBall x η)).of_forall_sdiff_eq_zero
      MeasurableSet.univ fun z hz => by rw [off z hz.2, mul_zero]).mono_set (subset_univ _)
  -- The real and the imaginary part.
  have part (L : ℂ →L[ℝ] ℝ) : L (∫ z in V, u z * scale rho η (x - z)) = L (u x) := by
    let v (z : R n) : ℝ := L (u z)
    have hv : Pde.MeanValue.Harm (V : Set (R n)) v := fun z hz =>
      ⟨L.contDiff.contDiffAt.comp z ((contDiffOn_infty.1 hu 2).contDiffAt
        (V.isOpen.mem_nhds hz)), by rw [lap_part L V.isOpen hu hz, hl z hz, map_zero]⟩
    obtain ⟨ρ, hρ, -, f, cf, hf, -⟩ := localize V.isOpen hv hη hx
    have mv := ((meanValue V.isOpen).1 hv).1
    have hfx : f x = v x := hf (mem_ball_self (hη.trans hρ))
    have key := smoothMean cf.continuous (x := x) hη fun t ht htη => by
      rw [hfx, ← mv x t ht ((closedBall_subset_closedBall htη.le).trans hx)]
      exact setIntegral_congr_fun measurableSet_ball fun y hy =>
        hf (ball_subset_ball (htη.trans hρ).le hy)
    have hpos : 0 < ∫ y : R n, bump η y := by
      rw [integral_bump hη]; exact mul_pos (pow_pos hη n) mass_pos
    rw [← L.integral_comp_comm hi]
    have pt (z : R n) : (V : Set (R n)).indicator (fun z => L (u z * scale rho η (x - z))) z =
        f z * bump η (x - z) / ∫ y : R n, bump η y := by
      have e0 : L (u z * scale rho η (x - z)) =
          v z * bump η (x - z) / ∫ y : R n, bump η y := by
        rw [scale_rho hη, mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul]
        simp only [v]; ring
      by_cases hz : z ∈ ball x η
      · rw [indicator_of_mem (hx (ball_subset_closedBall hz)), e0, hf (ball_subset_ball hρ.le hz)]
      · have hb : bump η (x - z) = 0 := bumpOff hη _ fun H => hz (by
          rw [mem_ball_zero_iff] at H; rwa [mem_ball, dist_comm, dist_eq_norm])
        by_cases hzV : z ∈ (V : Set (R n))
        · rw [indicator_of_mem hzV, e0, hb]; simp
        · rw [indicator_of_notMem hzV, hb]; simp
    rw [← integral_indicator V.isOpen.measurableSet, funext pt, integral_div,
      div_eq_iff hpos.ne', show L (u x) = f x from hfx.symm]
    exact key
  exact Complex.ext (part Complex.reCLM) (part Complex.imCLM)

/-- `(T_ε)_η = T_ε` on `U_{ε+η}`. -/
lemma smooth_smooth {T : Distr U} (hT : lapD T = 0) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {x : R n}
    (hx : x ∈ shrink U (ε + η)) :
    smooth (ofFun _ (smooth_locInt T rho_smooth rho_zero hε)) rho η x = smooth T rho ε x := by
  have hx' := shrink_shrink hε hη hx
  rw [smooth, average_eq _ (scale_small rho_smooth rho_zero hη) hx', ofFun_apply]
  exact average_harmonic (average_smoothOn T (scale_small rho_smooth rho_zero hε))
    (fun y hy => lap_smooth hT hε hy) hη hx'.2

/-- Step 1. `T_ε = T_η` on `U_{ε+η}`. -/
theorem smooth_eq {T : Distr U} (hT : lapD T = 0) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {x : R n}
    (hx : x ∈ shrink U (ε + η)) : smooth T rho ε x = smooth T rho η x := by
  rw [← smooth_smooth hT hε hη hx, ← smooth_smooth hT hη hε (add_comm ε η ▸ hx)]
  exact smooth_comm T rho_smooth rho_zero (fun x => rho_radial (norm_neg x)) hε hη hx

/-! ### Step 2 -/

omit [NeZero n] in
lemma shrink_anti {ε η : ℝ} (h : ε ≤ η) : (shrink U η : Set (R n)) ⊆ shrink U ε := fun _ hx =>
  ⟨hx.1, (closedBall_subset_closedBall h).trans hx.2⟩

open Classical in
/-- `h(x) = T_ε(x)` for an `ε` with `x ∈ U_{2ε}`. -/
noncomputable def limit (T : Distr U) (x : R n) : ℂ :=
  if h : ∃ ε : ℝ, 0 < ε ∧ x ∈ shrink U (2 * ε) then smooth T rho h.choose x else 0

/-- `h(x) = T_ε(x)` for all `ε` with `x ∈ U_{2ε}`. -/
lemma limit_eq {T : Distr U} (hT : lapD T = 0) {ε : ℝ} (hε : 0 < ε) {x : R n}
    (hx : x ∈ shrink U (2 * ε)) : limit T x = smooth T rho ε x := by
  have h : ∃ ε : ℝ, 0 < ε ∧ x ∈ shrink U (2 * ε) := ⟨ε, hε, hx⟩
  rw [limit, dite_eq_left h]
  obtain ⟨hη, hx'⟩ := h.choose_spec
  refine smooth_eq hT hη hε ?_
  rcases le_total h.choose ε with H | H
  · exact shrink_anti (by linarith) hx
  · exact shrink_anti (by linarith) hx'

omit [NeZero n] in
/-- For each `x ∈ U` there is an `ε > 0` with `x ∈ U_{2ε}`. -/
lemma exists_eps {x : R n} (hx : x ∈ U) : ∃ ε : ℝ, 0 < ε ∧ x ∈ shrink U (2 * ε) := by
  obtain ⟨δ, hδ, h⟩ := nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds hx)
  exact ⟨δ / 2, by positivity, hx, by rwa [mul_div_cancel₀ _ two_ne_zero]⟩

/-- `ana.distributions.weyl.proof`. Let `U ⊆ ℝⁿ` be open, `n ≥ 1`, and let `T` be a distribution on
`U` with `ΔT = 0`. Then there is a harmonic function `h` on `U`, that is a smooth function with
`Δh = 0`, such that `T(φ) = ∫_U h φ` for all `φ ∈ 𝒟(U)`. -/
theorem weyl (U : Opens (R n)) (T : Distr U) (hT : lapD T = 0) :
    ∃ h : R n → ℂ, ContDiffOn ℝ ∞ h U ∧ (∀ x ∈ U, lap h x = 0) ∧
      ∀ φ : Test U, T φ = ∫ x in U, h x * φ x := by
  have near {ε : ℝ} (hε : 0 < ε) : EqOn (limit T) (smooth T rho ε) (shrink U (2 * ε)) :=
    fun x hx => limit_eq hT hε hx
  refine ⟨limit T, fun x hx => ?_, fun x hx => ?_, fun φ => ?_⟩
  · obtain ⟨ε, hε, hx'⟩ := exists_eps hx
    have hs := (average_smoothOn T (scale_small rho_smooth rho_zero hε)).mono
      (shrink_anti (U := U) (show ε ≤ 2 * ε by linarith))
    exact (((hs.congr (near hε)).contDiffAt ((shrink U (2 * ε)).isOpen.mem_nhds hx'))).contDiffWithinAt
  · obtain ⟨ε, hε, hx'⟩ := exists_eps hx
    rw [← lap_smooth hT hε (shrink_anti (show ε ≤ 2 * ε by linarith) hx')]
    exact Finset.sum_congr rfl fun i _ => pd_congr (shrink U (2 * ε)).isOpen
      (pd_congr (shrink U (2 * ε)).isOpen (near hε) i) i hx'
  · -- `∫ h φ = ∫ T_ε φ → T(φ)`.
    have t2 : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mul_pos two_pos (show (0 : ℝ) < ε from hε)
    refine tendsto_nhds_unique (tendsto_smooth T rho_smooth rho_zero
      (fun x => rho_radial (norm_neg x)) rho_integral φ) (tendsto_const_nhds.congr' ?_)
    filter_upwards [t2.eventually (eventually_support φ), self_mem_nhdsWithin] with ε h hε
    have hε : 0 < ε := hε
    have z (V : Opens (R n)) (hV : tsupport φ ⊆ (V : Set (R n))) (g : R n → ℂ) :
        ∫ x in V, g x * φ x = ∫ x, g x * φ x := integral_eq g φ fun x hx =>
      image_eq_zero_of_notMem_tsupport fun H => hx (hV H)
    rw [z U φ.support, z (shrink U ε) (h.trans (shrink_anti (by linarith)))]
    congr 1; ext x
    by_cases hx : x ∈ tsupport φ
    · rw [near hε (h hx)]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]

end Arche.Lessons.Distributions.Weyl

import Mathlib

/-! A solution of `Δ w = f` on a disc, for the third step of `geo.riemann-roch.poisson.proof`.
The prose cites `ana.distributions.fundamental` for it. Here the solution is built from the
fundamental solution `1/(π z)` of the operator of Cauchy and Riemann, used twice. -/

open MeasureTheory Set Metric Complex Topology Filter Laplacian
open scoped ContDiff Convolution Real ComplexConjugate
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Potential

/-- `u_{z̄}` -/
def dbar (g : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ g z 1 + I * fderiv ℝ g z I) / 2
/-- `u_z` -/
def dz (g : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ g z 1 - I * fderiv ℝ g z I) / 2

lemma split (L : ℂ →L[ℝ] ℂ) (v : ℂ) : L v = v.re * L 1 + v.im * L I := by
  conv_lhs => rw [show v = v.re • (1:ℂ) + v.im • I by simp]
  rw [map_add, map_smul, map_smul, real_smul, real_smul]

def dir (θ : ℝ) : ℂ := Real.cos θ + Real.sin θ * I

lemma dir_re (θ : ℝ) : (dir θ).re = Real.cos θ := by simp [dir, -ofReal_cos, -ofReal_sin]
lemma dir_im (θ : ℝ) : (dir θ).im = Real.sin θ := by simp [dir, -ofReal_cos, -ofReal_sin]
lemma dir_sq (θ : ℝ) : normSq (dir θ) = 1 := by
  rw [normSq_apply, dir_re, dir_im]; nlinarith [Real.cos_sq_add_sin_sq θ]

lemma dir_ne (θ : ℝ) : dir θ ≠ 0 := by
  intro h
  have := dir_sq θ
  simp [h] at this

@[fun_prop] lemma dir_cont : Continuous dir := by unfold dir; fun_prop

lemma dir_deriv (θ : ℝ) : HasDerivAt dir (I * dir θ) θ := by
  have a := (Real.hasDerivAt_cos θ).ofReal_comp
  have b := (Real.hasDerivAt_sin θ).ofReal_comp.mul_const I
  convert a.add b using 1
  · rfl
  simp only [dir]; push_cast; linear_combination (Complex.sin θ) * I_sq

/-- `1/(π z)` is a fundamental solution, tested at the origin. -/
lemma pompeiu {g : ℂ → ℂ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    ∫ t, t⁻¹ * dbar g t = - π * g 0 := by
  have cd : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hd : ∀ z, HasFDerivAt g (fderiv ℝ g z) z := fun z =>
    (hg.differentiable one_ne_zero z).hasFDerivAt
  obtain ⟨R, Rpos, hR⟩ := (hc.fderiv (𝕜 := ℝ)).isBounded.subset_ball_lt 0 0
  obtain ⟨R', Rpos', hR'⟩ := hc.isBounded.subset_ball_lt 0 0
  have z1 : ∀ z, R ≤ ‖z‖ → fderiv ℝ g z = 0 := fun z hz => by
    by_contra h
    have := hR (subset_tsupport _ h); simp at this; linarith
  have z2 : ∀ z, R' ≤ ‖z‖ → g z = 0 := fun z hz => by
    by_contra h
    have := hR' (subset_tsupport _ h); simp at this; linarith
  have nd : ∀ (r θ : ℝ), 0 ≤ r → ‖(r:ℂ) * dir θ‖ = r := fun r θ hr => by
    have : ‖dir θ‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← normSq_eq_norm_sq, dir_sq]; simp
    simp [this, abs_of_nonneg hr]
  let A : ℝ × ℝ → ℂ := fun p => fderiv ℝ g (p.1 * dir p.2) (dir p.2)
  let B : ℝ × ℝ → ℂ := fun p => fderiv ℝ g (p.1 * dir p.2) (I * dir p.2)
  have cA : Continuous A := by unfold A; fun_prop
  have cB : Continuous B := by unfold B; fun_prop
  have int : ∀ F : ℝ × ℝ → ℂ, Continuous F → (∀ p, R ≤ p.1 → F p = 0) →
      IntegrableOn F (Ioi (0:ℝ) ×ˢ Ioo (-π) π) := by
    intro F cF hF
    have i : IntegrableOn F (Icc 0 R ×ˢ Icc (-π) π) :=
      cF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine IntegrableOn.of_forall_sdiff_eq_zero i (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨r, θ⟩ ⟨⟨h1, h2⟩, h3⟩
    refine hF _ (le_of_lt ?_)
    by_contra h
    exact h3 ⟨⟨le_of_lt h1, not_lt.1 h⟩, Ioo_subset_Icc_self h2⟩
  have iA := int A cA fun p hp => by
    simp only [A]; rw [z1 _ (by rw [nd _ _ (Rpos.le.trans hp)]; exact hp)]; simp
  have iB := int B cB fun p hp => by
    simp only [B]; rw [z1 _ (by rw [nd _ _ (Rpos.le.trans hp)]; exact hp)]; simp
  have pol : ∀ p ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π,
      p.1 • ((Complex.polarCoord.symm p)⁻¹ * dbar g (Complex.polarCoord.symm p))
        = 2⁻¹ * A p + 2⁻¹ * (I * B p) := by
    rintro ⟨r, θ⟩ ⟨h1, -⟩
    have hr : (r:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt h1)
    have e : Complex.polarCoord.symm (r, θ) = r * dir θ := by simp [dir]
    rw [e]
    simp only [A, B, dbar, real_smul]
    rw [split _ (dir θ), split _ (I * dir θ)]
    have re1 := dir_re θ
    have im1 := dir_im θ
    have re2 : (I * dir θ).re = -Real.sin θ := by simp [im1]
    have im2 : (I * dir θ).im = Real.cos θ := by simp [re1]
    rw [re1, im1, re2, im2]
    have inv : (dir θ)⁻¹ = Real.cos θ - Real.sin θ * I := by
      refine inv_eq_of_mul_eq_one_left ?_
      have := Real.cos_sq_add_sin_sq θ
      have h : ((Real.cos θ:ℂ))^2 + (Real.sin θ:ℂ)^2 = 1 := by exact_mod_cast this
      simp only [dir]
      linear_combination h - (Real.sin θ:ℂ)^2 * I_sq
    rw [mul_inv, inv]
    field_simp
    push_cast
    linear_combination (-(Complex.sin θ) * fderiv ℝ g (r * dir θ) I) * I_sq
  rw [← Complex.integral_comp_polarCoord_symm,
    show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl,
    setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) pol,
    integral_add (iA.const_mul _) ((iB.const_mul _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have eA : ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, A p = - (2 * π) * g 0 := by
    have prodr : volume.restrict (Ioi (0:ℝ) ×ˢ Ioo (-π) π)
        = (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-π) π)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [IntegrableOn, prodr] at iA
    rw [prodr, integral_prod_symm _ iA]
    have inner : ∀ θ : ℝ, ∫ r in Ioi (0:ℝ), A (r, θ) = - g 0 := by
      intro θ
      have hder : ∀ r ∈ Ici (0:ℝ), HasDerivAt (fun r : ℝ => g (r * dir θ)) (A (r, θ)) r := by
        intro r _
        have l : HasDerivAt (fun r : ℝ => (r:ℂ) * dir θ) (dir θ) r := by
          simpa using (hasDerivAt_id r).ofReal_comp.mul_const (dir θ)
        exact (hd _).comp_hasDerivAt r l
      have ev : ∀ᶠ r : ℝ in atTop, g (r * dir θ) = 0 := by
        filter_upwards [eventually_ge_atTop (max R' 0)] with r hr
        exact z2 _ (by rw [nd _ _ ((le_max_right _ _).trans hr)]; exact (le_max_left _ _).trans hr)
      have ii : IntegrableOn (fun r => A (r, θ)) (Ioi 0) := by
        have c1 : Continuous fun r => A (r, θ) := by fun_prop
        refine IntegrableOn.of_forall_sdiff_eq_zero
          (c1.continuousOn.integrableOn_Icc (a := 0) (b := R)) measurableSet_Ioi ?_
        rintro r ⟨h1, h2⟩
        have : R ≤ r := by
          by_contra h; exact h2 ⟨le_of_lt h1, (not_le.1 h).le⟩
        simp only [A]; rw [z1 _ (by rw [nd _ _ (le_of_lt h1)]; exact this)]; simp
      have := integral_Ioi_of_hasDerivAt_of_tendsto' hder ii
        (tendsto_const_nhds.congr' (ev.mono fun r h => h.symm))
      simpa using this
    simp_rw [inner]
    simp [measureReal_def, Real.pi_pos.le]
    ring_nf; simp
  have eB : ∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, B p = 0 := by
    have prodr : volume.restrict (Ioi (0:ℝ) ×ˢ Ioo (-π) π)
        = (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-π) π)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    rw [IntegrableOn, prodr] at iB
    rw [prodr, integral_prod _ iB]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
    have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hr)
    have hder : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => g (r * dir θ)) (r * B (r, θ)) θ := by
      intro θ
      have := (hd (r * dir θ)).comp_hasDerivAt θ ((dir_deriv θ).const_mul (r:ℂ))
      convert this using 1
      · rfl
      simp only [B]
      rw [← real_smul, ← map_smul]; simp
    have c1 : Continuous fun θ => (r:ℂ) * B (r, θ) := by fun_prop
    have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π)
      (fun θ _ => hder θ) (c1.intervalIntegrable _ _)
    have per : dir π = dir (-π) := by simp [dir]
    rw [per, sub_self, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
      at ftc
    exact (mul_eq_zero.1 ftc).resolve_left hr0
  rw [eA, eB]; ring

/-- The kernel `1/(π z)` is integrable over bounded sets. -/
lemma kernel : LocallyIntegrable (fun t : ℂ => (π * t)⁻¹) := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, Rpos, hR⟩ := hK.isBounded.subset_ball_lt 0 0
  refine IntegrableOn.mono_set ?_ hR
  have m : Measurable (fun t : ℂ => ((π:ℂ) * t)⁻¹) := by fun_prop
  refine ⟨m.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, ← lintegral_indicator measurableSet_ball,
    ← Complex.lintegral_comp_polarCoord_symm]
  have bd : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • (ball (0:ℂ) R).indicator
      (fun t : ℂ => ‖((π:ℂ) * t)⁻¹‖ₑ) (Complex.polarCoord.symm p)
      ≤ (Ioo 0 R ×ˢ Ioo (-π) π).indicator (fun _ => ENNReal.ofReal π⁻¹) p := by
    rintro ⟨r, θ⟩ ⟨h1, h2⟩
    simp only [mem_Ioi] at h1
    have nr : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm]; exact abs_of_pos h1
    by_cases h : r < R
    · rw [indicator_of_mem (mem_ball_zero_iff.2 (by rw [nr]; exact h)), indicator_of_mem (by exact ⟨⟨h1, h⟩, h2⟩),
        ← ofReal_norm, smul_eq_mul, ← ENNReal.ofReal_mul h1.le, norm_inv, norm_mul, nr]
      apply ENNReal.ofReal_le_ofReal
      have := Real.pi_pos
      simp only [norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      rw [mul_inv]; field_simp; exact le_rfl
    · rw [indicator_of_notMem (fun h' => h (by rw [mem_ball_zero_iff, nr] at h'; exact h'))]; simp
  refine (setLIntegral_mono' polarCoord.open_target.measurableSet bd).trans_lt ?_
  refine (setLIntegral_le_lintegral _ _).trans_lt ?_
  rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), setLIntegral_const,
    Measure.volume_eq_prod, Measure.prod_prod]
  simp [ENNReal.mul_lt_top_iff, Real.volume_Ioo]

/-- The transform of Cauchy. -/
def T (f : ℂ → ℂ) : ℂ → ℂ := (fun t : ℂ => (π * t)⁻¹) ⋆[ContinuousLinearMap.mul ℝ ℂ] f

lemma T_smooth {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (T f) :=
  hc.contDiff_convolution_right _ kernel (n := ⊤) hf

/-- `(T f)_{z̄} = f`. -/
lemma dbar_T {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (z : ℂ) :
    dbar (T f) z = f z := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have cf : Continuous (fderiv ℝ f) := hf1.continuous_fderiv one_ne_zero
  have D : ∀ v, fderiv ℝ (T f) z v = ∫ t : ℂ, (π * t)⁻¹ * fderiv ℝ f (z - t) v := by
    intro v
    have := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ) kernel hf1 z
    rw [T, this.fderiv, convolution_precompR_apply _ kernel (hc.fderiv ℝ) cf]
    rfl
  have ii : ∀ v, Integrable fun t : ℂ => ((π:ℂ) * t)⁻¹ * fderiv ℝ f (z - t) v := by
    intro v
    have h1 : HasCompactSupport fun a => fderiv ℝ f a v := by
      refine (hc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) (by simp)
    exact h1.convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) kernel (by fun_prop) z
  let g : ℂ → ℂ := fun t => f (z - t)
  have hg : ContDiff ℝ 1 g := by unfold g; fun_prop
  have cg : HasCompactSupport g := hc.comp_homeomorph (Homeomorph.subLeft z)
  have eg : ∀ t v, fderiv ℝ g t v = - fderiv ℝ f (z - t) v := by
    intro t v
    have h := ((hf1.differentiable one_ne_zero (z - t)).hasFDerivAt).comp t
      ((hasFDerivAt_id (𝕜 := ℝ) t).const_sub z)
    have : fderiv ℝ g t = _ := h.fderiv
    rw [this]; simp
  have P := pompeiu hg cg
  have e : ∀ t : ℂ, t⁻¹ * dbar g t = -(π/2) * ((π * t)⁻¹ * fderiv ℝ f (z - t) 1
      + I * ((π * t)⁻¹ * fderiv ℝ f (z - t) I)) := by
    intro t
    have := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [dbar, eg, mul_inv]; field_simp; ring
  simp_rw [e] at P
  rw [integral_const_mul, integral_add (ii 1) ((ii I).const_mul _), integral_const_mul,
    ← D, ← D] at P
  have := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [g, sub_zero] at P
  rw [dbar]
  have : (π:ℂ) * ((fderiv ℝ (T f) z 1 + I * fderiv ℝ (T f) z I) / 2) = π * f z := by
    linear_combination -P
  exact mul_left_cancel₀ ‹_› this

lemma dz_conj {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dz (fun z => conj (f z)) z = conj (dbar f z) := by
  have h : HasFDerivAt (fun z => conj (f z)) _ z :=
    (conjCLE.toContinuousLinearMap.hasFDerivAt (x := f z)).comp z hf.hasFDerivAt
  rw [dz, h.fderiv, dbar]
  simp [sub_eq_add_neg, map_ofNat]

/-- `Δ = 4 ∂ ∂̄`. -/
lemma laplace {V : ℂ → ℂ} (hV : ContDiff ℝ ∞ V) (z : ℂ) : (Δ V) z = 4 * dbar (dz V) z := by
  have h2 : ContDiff ℝ 1 (fderiv ℝ V) := hV.fderiv_right (by simp)
  have hd : HasFDerivAt (fderiv ℝ V) (fderiv ℝ (fderiv ℝ V) z) z :=
    (h2.differentiable one_ne_zero z).hasFDerivAt
  have sym : fderiv ℝ (fderiv ℝ V) z 1 I = fderiv ℝ (fderiv ℝ V) z I 1 :=
    (hV.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) 1 I
  have ap : ∀ v, HasFDerivAt (fun z => fderiv ℝ V z v)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ V) z)) z := fun v =>
    ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt).comp z hd
  have h0 := (((ap 1).sub ((ap I).const_mul I))).mul_const (2:ℂ)⁻¹
  have h : HasFDerivAt (dz V) _ z := h0
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, dbar, h.fderiv]
  simp only [iteratedFDeriv_two_apply]
  simp [sym]
  linear_combination (fderiv ℝ (fderiv ℝ V) z I I) * I_sq

/-- Local solution of Poisson's equation: `Δ w = f` on a disc, where `w` is smooth on the plane
and `0` far away. -/
theorem solve {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (c : ℂ) {r : ℝ}
    (hr : 0 < r) : ∃ w : ℂ → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      ∀ z ∈ ball c r, (Δ w) z = f z := by
  let χ : ContDiffBump c := ⟨r, r+1, hr, by linarith⟩
  have one : ∀ z ∈ ball c r, (fun z => χ z) =ᶠ[𝓝 z] fun _ => 1 := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact χ.one_of_mem_closedBall (ball_subset_closedBall hy)
  let f' : ℂ → ℂ := fun z => f z
  have hf' : ContDiff ℝ ∞ f' := ofRealCLM.contDiff.comp hf
  have hc' : HasCompactSupport f' := hc.comp_left (g := fun x : ℝ => (x:ℂ)) (by simp)
  let P : ℂ → ℂ := fun z => (χ z : ℂ) * T f' z
  have sP : ContDiff ℝ ∞ P := (ofRealCLM.contDiff.comp χ.contDiff).mul (T_smooth hf' hc')
  have cP : HasCompactSupport P :=
    (χ.hasCompactSupport.comp_left (g := fun x : ℝ => (x:ℂ)) (by simp)).mul_right
  let Q : ℂ → ℂ := fun z => conj (P z)
  have sQ : ContDiff ℝ ∞ Q := conjCLE.contDiff.comp sP
  have cQ : HasCompactSupport Q := cP.comp_left (g := fun x : ℂ => conj x) (by simp)
  let V : ℂ → ℂ := fun z => conj (T Q z)
  have sV : ContDiff ℝ ∞ V := conjCLE.contDiff.comp (T_smooth sQ cQ)
  have dV : dz V = P := by
    ext z
    rw [dz_conj ((T_smooth sQ cQ).differentiable (by simp) z), dbar_T sQ cQ]
    simp [Q]
  have LV : ∀ z ∈ ball c r, (Δ V) z = 4 * (f z : ℂ) := by
    intro z hz
    rw [laplace sV, dV]
    have : P =ᶠ[𝓝 z] T f' := by
      filter_upwards [one z hz] with y hy; simp [P, hy]
    rw [dbar, this.fderiv_eq]
    exact congrArg (4 * ·) (dbar_T hf' hc' z)
  let w : ℂ → ℝ := fun z => χ z * ((4:ℝ)⁻¹ * Complex.re (V z))
  have sR : ContDiff ℝ ∞ fun z => (V z).re := reCLM.contDiff.comp (f := V) sV
  refine ⟨w, χ.contDiff.mul (contDiff_const.mul sR), χ.hasCompactSupport.mul_right, ?_⟩
  intro z hz
  have ev : w =ᶠ[𝓝 z] (4:ℝ)⁻¹ • (reCLM ∘ V) := by
    filter_upwards [one z hz] with y hy; simp [w, hy]
  rw [(InnerProductSpace.laplacian_congr_nhds ev).eq_of_nhds,
    InnerProductSpace.laplacian_smul _ ((reCLM.contDiff.comp (f := V) sV).contDiffAt.of_le (by simp)),
    (sV.contDiffAt.of_le (by simp)).laplacian_CLM_comp_left]
  simp [LV z hz]

end Arche.Lessons.GeoRiemannRoch.Potential

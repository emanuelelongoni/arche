import Arche.Lessons.GeoRiemannRoch.Potential

/-! The lemma of Weyl in the plane, for the third step of `geo.riemann-roch.poisson.proof`.
The prose cites `ana.pde.weyl-lemma` for it. -/

open MeasureTheory Set Metric Complex Topology Filter Laplacian InnerProductSpace
open scoped ContDiff Convolution Real
noncomputable section
namespace Arche.Lessons.GeoRiemannRoch.Weyl

/-- The convolution of two real functions. -/
def conv (U g : ℂ → ℝ) : ℂ → ℝ := U ⋆[ContinuousLinearMap.mul ℝ ℝ] g

lemma conv_def (U g : ℂ → ℝ) (x : ℂ) : conv U g x = ∫ t, U t * g (x - t) := rfl

lemma conv_comm (U g : ℂ → ℝ) (x : ℂ) : conv U g x = ∫ t, g t * U (x - t) := by
  rw [conv_def, ← integral_sub_left_eq_self _ volume x]
  simp [mul_comm]

lemma lap {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (z : ℂ) :
    (Δ g) z = fderiv ℝ (fun y => fderiv ℝ g y 1) z 1 + fderiv ℝ (fun y => fderiv ℝ g y I) z I := by
  have h2 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by simp)
  have hd : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z :=
    (h2.differentiable one_ne_zero z).hasFDerivAt
  have ap : ∀ v : ℂ, HasFDerivAt (fun z => fderiv ℝ g z v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ g) z)) z := fun v =>
    ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt).comp z hd
  rw [laplacian_eq_iteratedFDeriv_complexPlane, (ap 1).fderiv, (ap I).fderiv]
  simp [iteratedFDeriv_two_apply]

lemma smooth_D {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (v : ℂ) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ g y v) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma supp_D {g : ℂ → ℝ} (hc : HasCompactSupport g) (v : ℂ) :
    HasCompactSupport (fun y => fderiv ℝ g y v) :=
  (hc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L v) (by simp)

lemma conv_smooth {U g : ℂ → ℝ} (hU : LocallyIntegrable U) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) : ContDiff ℝ ∞ (conv U g) :=
  hc.contDiff_convolution_right _ hU (n := ⊤) hg

lemma conv_D {U g : ℂ → ℝ} (hU : LocallyIntegrable U) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (v : ℂ) :
    (fun y => fderiv ℝ (conv U g) y v) = conv U (fun y => fderiv ℝ g y v) := by
  ext z
  have hf1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hU hf1 z
  rw [conv, this.fderiv, convolution_precompR_apply _ hU (hc.fderiv ℝ)
    (hf1.continuous_fderiv one_ne_zero)]
  rfl

lemma conv_int {U g : ℂ → ℝ} (hU : LocallyIntegrable U) (hg : Continuous g)
    (hc : HasCompactSupport g) (x : ℂ) : Integrable fun t => U t * g (x - t) :=
  hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hU hg x

lemma conv_lap {U g : ℂ → ℝ} (hU : LocallyIntegrable U) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (x : ℂ) :
    (Δ (conv U g)) x = ∫ t, U t * (Δ g) (x - t) := by
  rw [lap (conv_smooth hU hg hc), conv_D hU hg hc, conv_D hU hg hc]
  have e := fun v => congrFun (conv_D hU (smooth_D hg v) (supp_D hc v) v) x
  rw [e 1, e I, conv_def, conv_def, ← integral_add
    (conv_int hU (smooth_D (smooth_D hg _) _).continuous (supp_D (supp_D hc _) _) x)
    (conv_int hU (smooth_D (smooth_D hg _) _).continuous (supp_D (supp_D hc _) _) x)]
  simp_rw [lap hg, mul_add]

lemma lap_flip {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) (x t : ℂ) :
    (Δ fun t => g (x - t)) t = (Δ g) (x - t) := by
  have D : ∀ {k : ℂ → ℝ}, ContDiff ℝ ∞ k → ∀ s v,
      fderiv ℝ (fun t => k (x - t)) s v = - fderiv ℝ k (x - s) v := by
    intro k hk s v
    have h := ((hk.differentiable (by simp) (x - s)).hasFDerivAt).comp s
      ((hasFDerivAt_id (𝕜 := ℝ) s).const_sub x)
    have : fderiv ℝ (fun t => k (x - t)) s = _ := h.fderiv
    rw [this]; simp
  have hf : ContDiff ℝ ∞ fun t => g (x - t) := by fun_prop
  rw [lap hf, lap hg]
  simp_rw [D hg, fderiv_fun_neg, _root_.neg_apply, D (smooth_D hg _), neg_neg]

/-- A radial weight of integral one in a small disc. -/
def weight (δ : ℝ) (t : ℂ) : ℝ := Real.smoothTransition (1 - normSq t / δ^2)

lemma weight_smooth (δ : ℝ) : ContDiff ℝ ∞ (weight δ) := by
  have : ContDiff ℝ ∞ fun t : ℂ => normSq t := by
    have : (fun t : ℂ => normSq t) = fun t => ‖t‖^2 := by ext; exact normSq_eq_norm_sq _
    rw [this]; exact contDiff_norm_sq ℝ
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (this.div_const _))

lemma weight_zero {δ : ℝ} (hδ : 0 < δ) {t : ℂ} (h : δ ≤ ‖t‖) : weight δ t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos, one_le_div (by positivity), normSq_eq_norm_sq]
  gcongr

lemma weight_supp {δ : ℝ} (hδ : 0 < δ) : HasCompactSupport (weight δ) :=
  HasCompactSupport.intro (isCompact_closedBall 0 δ) fun t ht =>
    weight_zero hδ (by simp at ht; exact ht.le)

/-- The mean of a harmonic function for a radial weight is its value at the centre. -/
lemma radial {δ : ℝ} (hδ : 0 < δ) {h : ℂ → ℝ} (ch : Continuous h) {x : ℂ}
    (hh : HarmonicOnNhd h (closedBall x δ)) :
    ∫ t, weight δ t * h (x - t) = (∫ t, weight δ t) * h x := by
  have main : ∀ k : ℂ → ℝ, Continuous k → (∀ r ∈ Ioo 0 δ, Real.circleAverage k 0 r = k 0) →
      ∫ t, weight δ t * k t = (∫ r in Ioi (0:ℝ), r * weight δ r) * (2 * π) * k 0 := by
    intro k ck av
    rw [← Complex.integral_comp_polarCoord_symm,
      show polarCoord.target = Ioi (0:ℝ) ×ˢ Ioo (-π) π from rfl]
    have prodr : volume.restrict (Ioi (0:ℝ) ×ˢ Ioo (-π) π)
        = (volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioo (-π) π)) := by
      rw [Measure.volume_eq_prod, Measure.prod_restrict]
    let F : ℝ × ℝ → ℝ := fun p => p.1 * weight δ p.1 * k (circleMap 0 p.1 p.2)
    have cF : Continuous F := by
      have := (weight_smooth δ).continuous
      unfold F circleMap; fun_prop
    have eF : ∀ p : ℝ × ℝ, p.1 • (weight δ (Complex.polarCoord.symm p)
        * k (Complex.polarCoord.symm p)) = F p := by
      rintro ⟨r, θ⟩
      have e : Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
        simp [circleMap, exp_mul_I]
      rw [e]
      have : weight δ (circleMap 0 r θ) = weight δ r := by
        simp [weight, normSq_eq_norm_sq]
      simp [F, this, mul_assoc]
    simp_rw [eF]
    have iF : IntegrableOn F (Ioi (0:ℝ) ×ˢ Ioo (-π) π) := by
      have i : IntegrableOn F (Icc 0 δ ×ˢ Icc (-π) π) :=
        cF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      refine IntegrableOn.of_forall_sdiff_eq_zero i (measurableSet_Ioi.prod measurableSet_Ioo) ?_
      rintro ⟨r, θ⟩ ⟨⟨h1, h2⟩, h3⟩
      have : δ < r := by
        by_contra h; exact h3 ⟨⟨le_of_lt h1, not_lt.1 h⟩, Ioo_subset_Icc_self h2⟩
      simp only [F]
      rw [weight_zero hδ (by simpa [abs_of_pos (show (0:ℝ) < r from h1)] using this.le)]; simp
    rw [IntegrableOn, prodr] at iF
    rw [prodr, integral_prod _ iF, mul_assoc, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    simp only [F]
    rw [integral_const_mul]
    by_cases h : r < δ
    · have a := av r ⟨hr, h⟩
      rw [Real.circleAverage_eq_integral_add (-π), smul_eq_mul,
        inv_mul_eq_iff_eq_mul₀ (by positivity),
        intervalIntegral.integral_comp_add_right (fun θ => k (circleMap 0 r θ))] at a
      rw [show (0:ℝ) + -π = -π by ring, show 2 * π + -π = π by ring,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        integral_Ioc_eq_integral_Ioo] at a
      rw [a]
    · rw [weight_zero hδ (by simpa [abs_of_pos (show (0:ℝ) < r from hr)] using not_lt.1 h)]; simp
  have one := main (fun _ => 1) continuous_const (fun r _ => by simp [Real.circleAverage_const])
  simp only [mul_one] at one
  have two := main (fun t => h (x - t)) (by fun_prop) (fun r hr => by
    have hm : HarmonicOnNhd h (closedBall x |r|) := hh.mono
      (closedBall_subset_closedBall (by rw [abs_of_pos hr.1]; exact hr.2.le))
    have := InnerProductSpace.HarmonicOnNhd.circleAverage_eq hm
    simp only [sub_zero]
    rw [← this, Real.circleAverage_eq_integral_add π, Real.circleAverage]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [circleMap, add_mul, exp_add, sub_eq_add_neg])
  rw [two, one]; simp

lemma weight_pos {δ : ℝ} (hδ : 0 < δ) : 0 < ∫ t, weight δ t := by
  refine (weight_smooth δ).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (weight_supp hδ) (fun t => Real.smoothTransition.nonneg _) (x := 0) ?_
  simp [weight]

/-- Averages with a smooth weight and a radial weight may be interchanged. -/
lemma swap {U ρ η : ℂ → ℝ} (hU : Integrable U) (cρ : Continuous ρ) (hρ : HasCompactSupport ρ)
    (cη : Continuous η) (hη : HasCompactSupport η) (x : ℂ) :
    ∫ s, ρ s * conv U η (x - s) = ∫ t, η t * conv U ρ (x - t) := by
  have iη : Integrable η := cη.integrable_of_hasCompactSupport hη
  have base : Integrable (fun p : ℂ × ℂ => η p.2 * U (p.1 - p.2)) (volume.prod volume) :=
    iη.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hU
  have mp : MeasurePreserving (fun p : ℂ × ℂ => (x - p.1, p.2)) (volume.prod volume)
      (volume.prod volume) :=
    (Measure.measurePreserving_sub_left volume x).prod (MeasurePreserving.id volume)
  have b2 : Integrable (fun p : ℂ × ℂ => η p.2 * U (x - p.1 - p.2)) (volume.prod volume) :=
    mp.integrable_comp_of_integrable base
  obtain ⟨C, hC⟩ := cρ.bounded_above_of_compact_support hρ
  have b3 : Integrable (fun p : ℂ × ℂ => ρ p.1 * (η p.2 * U (x - p.1 - p.2)))
      (volume.prod volume) :=
    b2.bdd_mul (cρ.comp continuous_fst).aestronglyMeasurable (ae_of_all _ fun p => hC p.1)
  simp_rw [conv_comm, ← integral_const_mul]
  rw [integral_integral_swap b3]
  refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun s => ?_))
  simp only [sub_right_comm x s t]; ring

/-- **Weyl's lemma** in the plane. -/
theorem weyl {u : ℂ → ℝ} {c : ℂ} {δ : ℝ} (hδ : 0 < δ) (hu : IntegrableOn u (ball c (4*δ)))
    (weak : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball c (4*δ) →
      ∫ t, u t * (Δ φ) t = 0) :
    ∃ v : ℂ → ℝ, ContDiff ℝ ∞ v ∧ ∀ᵐ x, x ∈ ball c δ → u x = v x := by
  let U := (ball c (4*δ)).indicator u
  have iU : Integrable U := hu.integrable_indicator measurableSet_ball
  have lU := iU.locallyIntegrable
  let m := ∫ t, weight δ t
  have mpos : 0 < m := weight_pos hδ
  let v : ℂ → ℝ := fun x => m⁻¹ * conv U (weight δ) x
  have sm := conv_smooth lU (weight_smooth δ) (weight_supp hδ)
  refine ⟨v, contDiff_const.mul sm, ?_⟩
  let η : ℕ → ContDiffBump (0:ℂ) := fun n =>
    ⟨δ / (n+2) / 2, δ / (n+2), by positivity, half_lt_self (by positivity)⟩
  have out : ∀ n, (η n).rOut < δ := fun n => by
    simp only [η]; rw [div_lt_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have lim : Tendsto (fun n => (η n).rOut) atTop (𝓝 0) := by
    simp only [η]
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let e : ℕ → ℂ → ℝ := fun n => (η n).normed volume
  have se : ∀ n, ContDiff ℝ ∞ (e n) := fun n => (η n).contDiff_normed
  have ce : ∀ n, HasCompactSupport (e n) := fun n => (η n).hasCompactSupport_normed
  -- the averages of `u` are harmonic
  have harm : ∀ n, ∀ y ∈ ball c (3*δ), (Δ (conv U (e n))) y = 0 := by
    intro n y hy
    rw [conv_lap lU (se n) (ce n)]
    have sφ : ContDiff ℝ ∞ fun t => e n (y - t) := (se n).comp (by fun_prop)
    have cφ : HasCompactSupport fun t => e n (y - t) := (ce n).comp_homeomorph (Homeomorph.subLeft y)
    have tφ : tsupport (fun t => e n (y - t)) ⊆ ball c (4*δ) := by
      refine (closure_minimal (t := closedBall y (η n).rOut) ?_ isClosed_closedBall).trans ?_
      · intro t ht
        have : y - t ∈ Function.support (e n) := ht
        rw [ContDiffBump.support_normed_eq, mem_ball_zero_iff] at this
        rw [mem_closedBall, dist_comm, dist_eq_norm]; exact this.le
      · intro t ht
        have h1 := mem_ball.1 hy
        have h2 := mem_closedBall.1 ht
        rw [mem_ball]
        linarith [dist_triangle t y c, out n]
    rw [← weak _ sφ cφ tφ]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [U, lap_flip (se n)]
    by_cases ht : t ∈ ball c (4*δ)
    · rw [indicator_of_mem ht]
    · have z : (Δ fun t => e n (y - t)) t = 0 := by
        have : (fun t => e n (y - t)) =ᶠ[𝓝 t] fun _ => 0 :=
          notMem_tsupport_iff_eventuallyEq.1 (fun h => ht (tφ h))
        rw [(laplacian_congr_nhds this).eq_of_nhds]; simp
      rw [lap_flip (se n)] at z
      rw [z]; simp
  -- so averaging them with a radial weight changes nothing
  have fix : ∀ n, ∀ x ∈ ball c δ, ∫ t, e n t * v (x - t) = conv U (e n) x := by
    intro n x hx
    have cn := conv_smooth lU (se n) (ce n)
    have hh : HarmonicOnNhd (conv U (e n)) (closedBall x δ) := by
      intro y hy
      have : ball c (3*δ) ∈ 𝓝 y := isOpen_ball.mem_nhds (by
        have h1 := mem_ball.1 hx
        have h2 := mem_closedBall.1 hy
        rw [mem_ball]; linarith [dist_triangle y x c])
      exact ⟨(cn.contDiffAt).of_le (by simp), by filter_upwards [this] with z hz using harm n z hz⟩
    have r := radial hδ cn.continuous hh
    rw [swap iU (weight_smooth δ).continuous (weight_supp hδ) (se n).continuous (ce n)] at r
    simp only [v, mul_left_comm _ m⁻¹]
    rw [integral_const_mul, r]
    exact inv_mul_cancel_left₀ mpos.ne' _
  have ae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (φ := η) (K := 2) lim (Eventually.of_forall fun n => by simp only [η]; linarith) lU
  filter_upwards [ae] with x hx hxb
  have a : Tendsto (fun n => conv U (e n) x) atTop (𝓝 (U x)) := by
    refine hx.congr fun n => ?_
    rw [conv_comm]; rfl
  have b : Tendsto (fun n => conv U (e n) x) atTop (𝓝 (v x)) := by
    refine (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) (φ := η) lim
      (contDiff_const.mul sm).continuous x).congr fun n => ?_
    rw [← fix n x hxb]; rfl
  have := tendsto_nhds_unique a b
  simp only [U] at this
  rwa [indicator_of_mem (ball_subset_ball (by linarith) hxb)] at this

/-- Integration by parts, twice, for functions with compact support. -/
lemma green {w φ : ℂ → ℝ} (hw : ContDiff ℝ ∞ w) (cw : HasCompactSupport w) (hφ : ContDiff ℝ ∞ φ)
    (cφ : HasCompactSupport φ) : ∫ t, w t * (Δ φ) t = ∫ t, (Δ w) t * φ t := by
  have := SchwartzMap.integral_mul_laplacian_right_eq_left (μ := volume)
    (cw.toSchwartzMap hw) (cφ.toSchwartzMap hφ)
  simp only [SchwartzMap.laplacian_apply] at this
  exact this

/-- Step 3 of `geo.riemann-roch.poisson.proof` in one chart: subtract a solution on the disc and
apply Weyl's lemma. -/
theorem regular {u f : ℂ → ℝ} {c : ℂ} {δ : ℝ} (hδ : 0 < δ) (hu : IntegrableOn u (ball c (4*δ)))
    (hf : ContDiffOn ℝ ∞ f (ball c (6*δ)))
    (weak : ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ ball c (4*δ) →
      ∫ t, u t * (Δ φ) t = ∫ t, f t * φ t) :
    ∃ v : ℂ → ℝ, ContDiff ℝ ∞ v ∧ ∀ᵐ x, x ∈ ball c δ → u x = v x := by
  let χ : ContDiffBump c := ⟨4*δ, 5*δ, by positivity, by linarith⟩
  let F : ℂ → ℝ := fun z => χ z * f z
  have sF : ContDiff ℝ ∞ F := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball c (6*δ)
    · exact χ.contDiff.contDiffAt.mul (hf.contDiffAt (isOpen_ball.mem_nhds hz))
    · have : F =ᶠ[𝓝 z] fun _ => 0 := by
        have h : z ∉ tsupport χ := by
          rw [χ.tsupport_eq]; intro h
          exact hz (closedBall_subset_ball (by simp only [χ]; linarith) h)
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with y hy
        simp only [F]; rw [hy]; simp
      exact contDiffAt_const.congr_of_eventuallyEq this
  obtain ⟨w, sw, cw, ew⟩ := Potential.solve sF χ.hasCompactSupport.mul_right c
    (show 0 < 4*δ by positivity)
  have hw : ∀ z ∈ ball c (4*δ), (Δ w) z = f z := fun z hz => by
    rw [ew z hz]; simp only [F]
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_mul]
  have iw : IntegrableOn w (ball c (4*δ)) :=
    (sw.continuous.integrable_of_hasCompactSupport cw).integrableOn
  obtain ⟨v, sv, ev⟩ := weyl hδ (hu.sub iw) fun φ sφ cφ tφ => by
    have cL : HasCompactSupport (Δ φ) := by
      refine HasCompactSupport.intro cφ fun t ht => ?_
      rw [(laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 ht)).eq_of_nhds]
      exact congrFun (laplacian_const (c := (0:ℝ))) t
    have c0 : Continuous (Δ φ) := by
      have : (Δ φ) = fun z => fderiv ℝ (fun y => fderiv ℝ φ y 1) z 1
          + fderiv ℝ (fun y => fderiv ℝ φ y I) z I := funext (lap sφ)
      rw [this]
      exact ((smooth_D (smooth_D sφ _) _).add (smooth_D (smooth_D sφ _) _)).continuous
    have zero : ∀ t ∉ ball c (4*δ), (Δ φ) t = 0 := fun t ht => by
      rw [(laplacian_congr_nhds
        (notMem_tsupport_iff_eventuallyEq.1 (fun h => ht (tφ h)))).eq_of_nhds]
      exact congrFun (laplacian_const (c := (0:ℝ))) t
    have i1 : Integrable fun t => u t * (Δ φ) t := by
      obtain ⟨C, hC⟩ := c0.bounded_above_of_compact_support cL
      have : IntegrableOn (fun t => u t * (Δ φ) t) (ball c (4*δ)) :=
        hu.mul_bdd c0.aestronglyMeasurable (ae_of_all _ hC)
      exact integrableOn_univ.1 (this.of_forall_sdiff_eq_zero MeasurableSet.univ
        fun t ht => by rw [zero t ht.2, mul_zero])
    have i2 : Integrable fun t => w t * (Δ φ) t :=
      (sw.continuous.mul c0).integrable_of_hasCompactSupport cL.mul_left
    simp only [Pi.sub_apply, sub_mul]
    rw [integral_sub i1 i2, weak φ sφ cφ tφ, green sw cw sφ cφ, sub_eq_zero]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ ball c (4*δ)
    · simp only [hw t ht]
    · simp only [image_eq_zero_of_notMem_tsupport (fun h => ht (tφ h)), mul_zero]
  refine ⟨v + w, sv.add sw, ?_⟩
  filter_upwards [ev] with x hx hb
  have := hx hb
  simp only [Pi.sub_apply, Pi.add_apply] at this ⊢; linarith

end Arche.Lessons.GeoRiemannRoch.Weyl

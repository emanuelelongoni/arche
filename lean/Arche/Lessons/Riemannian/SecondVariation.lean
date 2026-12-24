import Arche.Lessons.Riemannian.Exponential
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface

/-!
# The second variation of the length

The certificate differentiates the speed `|∂_t f|` twice under the integral sign, as the proof does.
-/

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff Interval Manifold Topology

noncomputable section

namespace Arche.Lessons.Riemannian.SecondVariation

/-! ### Differentiation under the integral sign -/

theorem zero_mem {ε : ℝ} (hε : 0 < ε) : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩

/-- A condition that is open and holds for `s = 0` holds for all small `|s|`, as `[0, ℓ]` is
compact. -/
theorem tube {X : Type*} [TopologicalSpace X] {φ : ℝ × ℝ → X} {ε ℓ : ℝ} (hε : 0 < ε)
    (hφ : ContinuousOn φ (Ioo (-ε) ε ×ˢ Icc 0 ℓ)) {O : Set X} (hO : IsOpen O)
    (h : ∀ t ∈ Icc 0 ℓ, φ (0, t) ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Icc 0 ℓ, φ (s, t) ∈ O := by
  obtain ⟨P, hP, he⟩ := continuousOn_iff'.1 hφ O hO
  obtain ⟨A, B, hA, -, h0A, hB, hAB⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_Icc (a := (0 : ℝ)) (b := ℓ)) hP (by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      obtain rfl : s = 0 := hs
      exact (he.subset ⟨h t ht, zero_mem hε, ht⟩).1)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hA 0 (h0A rfl)
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  refine ⟨min δ ε, lt_min hδ hε, min_le_right _ _, fun s hs t ht ↦ ?_⟩
  have h1 : s ∈ Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hs
  have h2 : s ∈ Ioo (-ε) ε := Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _) hs
  exact (he.symm.subset ⟨hAB (mk_mem_prod (hball h1) (hB ht)), h2, ht⟩).1

theorem uniqueDiffOn_strip {ε ℓ : ℝ} (hℓ : 0 < ℓ) :
    UniqueDiffOn ℝ (Ioo (-ε) ε ×ˢ Icc (0 : ℝ) ℓ) := isOpen_Ioo.uniqueDiffOn.prod (uniqueDiffOn_Icc hℓ)

/-- Differentiation of a smooth function by the parameter, under the integral sign. -/
theorem param {ε ℓ : ℝ} (hℓ : 0 < ℓ) {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (Ioo (-ε) ε ×ˢ Icc 0 ℓ)) :
    ∃ g₁ : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ g₁ (Ioo (-ε) ε ×ˢ Icc 0 ℓ) ∧
      (∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Icc 0 ℓ, HasDerivAt (fun s ↦ g (s, t)) (g₁ (s, t)) s) ∧
      ∀ s ∈ Ioo (-ε) ε,
        HasDerivAt (fun s ↦ ∫ t in (0 : ℝ)..ℓ, g (s, t)) (∫ t in (0 : ℝ)..ℓ, g₁ (s, t)) s := by
  have hud := uniqueDiffOn_strip (ε := ε) hℓ
  let g₁ : ℝ × ℝ → ℝ := fun z ↦ fderivWithin ℝ g (Ioo (-ε) ε ×ˢ Icc 0 ℓ) z (1, 0)
  have h1 : ContDiffOn ℝ ∞ g₁ (Ioo (-ε) ε ×ˢ Icc 0 ℓ) :=
    (hg.fderivWithin hud (m := ∞) (by simp)).clm_apply contDiffOn_const
  have h2 : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ Icc 0 ℓ, HasDerivAt (fun s ↦ g (s, t)) (g₁ (s, t)) s := by
    intro s hs t ht
    have hd := (hg.differentiableOn (by simp) (s, t) ⟨hs, ht⟩).hasFDerivWithinAt
    have hl : HasDerivWithinAt (fun s : ℝ ↦ (s, t)) ((1 : ℝ), (0 : ℝ)) (Ioo (-ε) ε) s :=
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)).hasDerivWithinAt
    exact (hd.comp_hasDerivWithinAt s hl (show MapsTo (fun s : ℝ ↦ (s, t)) (Ioo (-ε) ε)
      (Ioo (-ε) ε ×ˢ Icc 0 ℓ) from fun r hr ↦ ⟨hr, ht⟩)).hasDerivAt (isOpen_Ioo.mem_nhds hs)
  have hslice : ∀ {k : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ k (Ioo (-ε) ε ×ˢ Icc 0 ℓ) → ∀ s ∈ Ioo (-ε) ε,
      ContinuousOn (fun t ↦ k (s, t)) (uIcc 0 ℓ) := fun hk s hs ↦ by
    rw [uIcc_of_le hℓ.le]
    exact hk.continuousOn.comp (by fun_prop) fun t ht ↦ ⟨hs, ht⟩
  refine ⟨g₁, h1, h2, fun s hs ↦ ?_⟩
  have hK : Icc ((s - ε) / 2) ((s + ε) / 2) ⊆ Ioo (-ε) ε := fun r hr ↦
    ⟨by linarith [hr.1, hs.1], by linarith [hr.2, hs.2]⟩
  have hn : Icc ((s - ε) / 2) ((s + ε) / 2) ∈ 𝓝 s :=
    Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (h1.continuousOn.mono (prod_mono_left hK))
  have hI : Ι 0 ℓ ⊆ Icc 0 ℓ := by rw [uIoc_of_le hℓ.le]; exact Ioc_subset_Icc_self
  have hmeas : ∀ {k : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ k (Ioo (-ε) ε ×ˢ Icc 0 ℓ) → ∀ s ∈ Ioo (-ε) ε,
      AEStronglyMeasurable (fun t ↦ k (s, t)) (volume.restrict (Ι 0 ℓ)) := fun hk s hs ↦
    ((hslice hk s hs).intervalIntegrable).def'.aestronglyMeasurable
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s t ↦ g (s, t)) (F' := fun s t ↦ g₁ (s, t)) (bound := fun _ ↦ C) hn
    (mem_of_superset (isOpen_Ioo.mem_nhds hs) fun r hr ↦ hmeas hg r hr)
    (hslice hg s hs).intervalIntegrable (hmeas h1 s hs)
    (Eventually.of_forall fun t ht r hr ↦ hC (r, t) ⟨hr, hI ht⟩) intervalIntegrable_const
    (Eventually.of_forall fun t ht r hr ↦ h2 r (hK hr) t (hI ht))).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "∇" => leviCivitaConnection I M

/-- A smooth family of curves on `[0, ℓ]`, for the parameters `|s| < ε`. -/
abbrev Smooth (I : ModelWithCorners ℝ E H) (f : ℝ → ℝ → M) (ε ℓ : ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ f z.1 z.2) (Ioo (-ε) ε ×ˢ Icc 0 ℓ)

section fields

variable {f : ℝ → ℝ → M} {ε ℓ : ℝ}

omit [FiniteDimensional ℝ E] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem partial_smooth (hℓ : 0 < ℓ) (hf : Smooth I f ε ℓ) (e : ℝ × ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (f z.1 z.2)
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ f z.1 z.2) (Ioo (-ε) ε ×ˢ Icc 0 ℓ) z e))
      (Ioo (-ε) ε ×ˢ Icc 0 ℓ) :=
  (hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_strip hℓ))).comp
      (TauCeti.contMDiff_tangentBundle_mk_const e).contMDiffOn fun _ hz ↦ hz

omit [FiniteDimensional ℝ E] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M] in
theorem partial_s (hf : Smooth I f ε ℓ) {s t : ℝ} (hs : s ∈ Ioo (-ε) ε) (ht : t ∈ Icc 0 ℓ) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ f z.1 z.2) (Ioo (-ε) ε ×ˢ Icc 0 ℓ) (s, t) (1, 0) =
      curveVelocity I (fun s ↦ f s t) s := by
  have hd := ((hf (s, t) ⟨hs, ht⟩).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hl : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ ↦ (s, t)) s
      (ContinuousLinearMap.inl ℝ ℝ ℝ) := (hasFDerivAt_prodMk_left s t).hasMFDerivAt
  have hc : HasMFDerivAt 𝓘(ℝ) I (fun s ↦ f s t) s _ :=
    (hd.comp s hl.hasMFDerivWithinAt
      (show Ioo (-ε) ε ⊆ (fun s : ℝ ↦ (s, t)) ⁻¹' (Ioo (-ε) ε ×ˢ Icc 0 ℓ) from
        fun s hs ↦ ⟨hs, ht⟩)).hasMFDerivAt (isOpen_Ioo.mem_nhds hs)
  rw [curveVelocity_apply, hc.mfderiv]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M] in
theorem partial_t (hℓ : 0 < ℓ) (hf : Smooth I f ε ℓ) {s t : ℝ} (hs : s ∈ Ioo (-ε) ε)
    (ht : t ∈ Icc 0 ℓ) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ f z.1 z.2) (Ioo (-ε) ε ×ˢ Icc 0 ℓ) (s, t) (0, 1) =
      curveVelocityWithin I (f s) (Icc 0 ℓ) t := by
  have hd := ((hf (s, t) ⟨hs, ht⟩).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hl : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ ↦ (s, t)) t
      (ContinuousLinearMap.inr ℝ ℝ ℝ) := (hasFDerivAt_prodMk_right s t).hasMFDerivAt
  have hc : HasMFDerivWithinAt 𝓘(ℝ) I (f s) (Icc 0 ℓ) t _ :=
    hd.comp t hl.hasMFDerivWithinAt
      (show Icc 0 ℓ ⊆ (fun t : ℝ ↦ (s, t)) ⁻¹' (Ioo (-ε) ε ×ˢ Icc 0 ℓ) from fun t ht ↦ ⟨hs, ht⟩)
  rw [curveVelocityWithin_apply,
    hc.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc hℓ t ht))]
  rfl

variable (I) in
/-- The square `|∂_t f|²` of the speed. -/
def speedSq (f : ℝ → ℝ → M) (ℓ : ℝ) (z : ℝ × ℝ) : ℝ :=
  inner ℝ (curveVelocityWithin I (f z.1) (Icc 0 ℓ) z.2) (curveVelocityWithin I (f z.1) (Icc 0 ℓ) z.2)

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem speedSq_smooth (hℓ : 0 < ℓ) (hf : Smooth I f ε ℓ) :
    ContDiffOn ℝ ∞ (speedSq I f ℓ) (Ioo (-ε) ε ×ˢ Icc 0 ℓ) := by
  have h := partial_smooth hℓ hf (0, 1)
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (fun z : ℝ × ℝ ↦ (inner ℝ
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ f z.1 z.2) (Ioo (-ε) ε ×ˢ Icc 0 ℓ) z (0, 1))
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun z : ℝ × ℝ ↦ f z.1 z.2) (Ioo (-ε) ε ×ˢ Icc 0 ℓ) z (0, 1)) :
        ℝ)) (Ioo (-ε) ε ×ˢ Icc 0 ℓ) :=
    ContMDiffOn.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x)
      (b := fun z : ℝ × ℝ ↦ f z.1 z.2) h h
  refine (contMDiffOn_iff_contDiffOn.1 h2).congr fun z hz ↦ ?_
  rw [speedSq, ← partial_t hℓ hf hz.1 hz.2]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The length of `f(s, ·)` as the integral of the speed. -/
theorem length_eq (hℓ : 0 < ℓ) (hf : Smooth I f ε ℓ) {s : ℝ} (hs : s ∈ Ioo (-ε) ε) :
    (pathELength I (f s) 0 ℓ).toReal = ∫ t in (0 : ℝ)..ℓ, √(speedSq I f ℓ (s, t)) := by
  have hcont : ContinuousOn (fun t ↦ √(speedSq I f ℓ (s, t))) (Icc 0 ℓ) :=
    ((speedSq_smooth hℓ hf).continuousOn.comp (by fun_prop) fun t ht ↦ ⟨hs, ht⟩).sqrt
  rw [intervalIntegral.integral_of_le hℓ.le, ← integral_Icc_eq_integral_Ioc,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t ↦ Real.sqrt_nonneg _)
      (hcont.aestronglyMeasurable measurableSet_Icc), pathELength_eq_lintegral_mfderivWithin_Icc]
  congr 1
  refine lintegral_congr fun t ↦ ?_
  rw [speedSq, ← norm_eq_sqrt_real_inner, ofReal_norm, curveVelocityWithin_apply]
  rfl

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem length_ne_top (hℓ : 0 < ℓ) (hf : Smooth I f ε ℓ) {s : ℝ} (hs : s ∈ Ioo (-ε) ε) :
    pathELength I (f s) 0 ℓ ≠ ⊤ := by
  have hcont : ContinuousOn (fun t ↦ √(speedSq I f ℓ (s, t))) (Icc 0 ℓ) :=
    ((speedSq_smooth hℓ hf).continuousOn.comp (by fun_prop) fun t ht ↦ ⟨hs, ht⟩).sqrt
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  refine (lt_of_eq_of_lt (lintegral_congr fun t ↦ ?_)
    (hcont.integrableOn_compact isCompact_Icc).lintegral_lt_top).ne
  rw [speedSq, ← norm_eq_sqrt_real_inner, ofReal_norm, curveVelocityWithin_apply]
  rfl

/-! ### The derivatives of the speed at an interior parameter -/

/-- The variation field `V = ∂_s f(0, ·)`. -/
def field (I : ModelWithCorners ℝ E H) (f : ℝ → ℝ → M) (t : ℝ) : TangentSpace I (f 0 t) :=
  curveVelocity I (fun s ↦ f s t) 0

variable (I) in
/-- The field `A = D_s ∂_s f(0, ·)`. -/
def acc (f : ℝ → ℝ → M) (t : ℝ) :
    TangentSpace I (f 0 t) := acceleration (leviCivitaConnection I M) (fun s ↦ f s t) 0

omit [FiniteDimensional ℝ E] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M] in
theorem smoothAt (hf : Smooth I f ε ℓ) {s t : ℝ} (hs : s ∈ Ioo (-ε) ε) (ht : t ∈ Ioo 0 ℓ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ f z.1 z.2) (s, t) :=
  hf.contMDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds hs) (Icc_mem_nhds ht.1 ht.2))

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem speedSq_interior {s t : ℝ} (ht : t ∈ Ioo 0 ℓ) : speedSq I f ℓ (s, t) =
    inner ℝ (curveVelocity I (f s) t) (curveVelocity I (f s) t) := by
  rw [speedSq, curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

omit [T2Space M] in
theorem speedSq_deriv (hf : Smooth I f ε ℓ) {s t : ℝ} (hs : s ∈ Ioo (-ε) ε) (ht : t ∈ Ioo 0 ℓ) :
    HasDerivAt (fun s ↦ speedSq I f ℓ (s, t))
      (2 * inner ℝ (alongCurve (∇) (fun s ↦ f s t) (fun s ↦ curveVelocity I (f s) t) s)
        (curveVelocity I (f s) t)) s := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hT := (smoothAt hf hs ht).contMDiffAt_curveVelocity_snd_slice (m := 1) (by norm_cast)
  have hd := TauCeti.Manifold.differentiableAt_sectionCoord _ _ (hT.mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (f s t))
  have hc : MDifferentiableAt 𝓘(ℝ) I (fun s ↦ f s t) s :=
    ((contMDiff_proj (TangentSpace I)).contMDiffAt.comp s hT).mdifferentiableAt (by simp)
  have h := hm.hasDerivAt_inner_alongCurve hc hd hd
  simp only [speedSq_interior ht]
  refine h.congr_deriv ?_
  rw [real_inner_comm (curveVelocity I (f s) t)]
  ring

omit [T2Space M] in
/-- `∂_s |T| = ⟨D_s T, T⟩ / |T|`. -/
theorem speed_deriv (hf : Smooth I f ε ℓ) {s t : ℝ} (hs : s ∈ Ioo (-ε) ε) (ht : t ∈ Ioo 0 ℓ)
    (h0 : speedSq I f ℓ (s, t) ≠ 0) :
    HasDerivAt (fun s ↦ √(speedSq I f ℓ (s, t)))
      (inner ℝ (alongCurve (∇) (fun s ↦ f s t) (fun s ↦ curveVelocity I (f s) t) s)
        (curveVelocity I (f s) t) / √(speedSq I f ℓ (s, t))) s :=
  ((speedSq_deriv hf hs ht).sqrt h0).congr_deriv (mul_div_mul_left _ _ two_ne_zero)

omit [T2Space M] in
/-- `D_s T = D_t S`. -/
theorem exchange (hf : Smooth I f ε ℓ) {s t : ℝ} (hs : s ∈ Ioo (-ε) ε) (ht : t ∈ Ioo 0 ℓ) :
    alongCurve (∇) (fun s ↦ f s t) (fun s ↦ curveVelocity I (f s) t) s =
      alongCurve (∇) (f s) (fun t ↦ curveVelocity I (fun s ↦ f s t) s) t := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  exact (alongCurve_curveVelocity_comm _
    ((isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)) (f := f)
    ((smoothAt hf hs ht).of_le (by simp))).symm

omit [FiniteDimensional ℝ E] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- `S = ∂_s f` is a smooth field along the surface. -/
theorem S_smooth (hf : Smooth I f ε ℓ) {s t : ℝ} (hs : s ∈ Ioo (-ε) ε) (ht : t ∈ Ioo 0 ℓ) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 2 (fun z : ℝ × ℝ ↦
      TotalSpace.mk' E (f z.1 z.2) (curveVelocity I (fun s ↦ f s z.2) z.1)) (s, t) :=
  (smoothAt hf hs ht).contMDiffAt_curveVelocity_fst (by norm_cast)

/-- The second derivative of the speed at `s = 0`, where `|T| = 1`. -/
theorem speed_deriv_two (hf : Smooth I f ε ℓ) (hε : 0 < ε) {t : ℝ} (ht : t ∈ Ioo 0 ℓ)
    (h1 : speedSq I f ℓ (0, t) = 1) :
    HasDerivAt (fun s ↦ inner ℝ (alongCurve (∇) (fun s ↦ f s t)
        (fun s ↦ curveVelocity I (f s) t) s) (curveVelocity I (f s) t) / √(speedSq I f ℓ (s, t)))
      (inner ℝ (alongCurve (∇) (f 0) (acc I f) t) (curveVelocity I (f 0) t) -
        inner ℝ ((∇).curvatureTensor (f 0 t) (field I f t) (curveVelocity I (f 0) t)
          (curveVelocity I (f 0) t)) (field I f t) +
        inner ℝ (alongCurve (∇) (f 0) (field I f) t) (alongCurve (∇) (f 0) (field I f) t) -
        inner ℝ (alongCurve (∇) (f 0) (field I f) t) (curveVelocity I (f 0) t) ^ 2) 0 := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have h0 := zero_mem hε
  have hT := (smoothAt hf h0 ht).contMDiffAt_curveVelocity_snd_slice (m := 2) (by norm_cast)
  have hmem := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (f 0 t)
  have hd := TauCeti.Manifold.differentiableAt_sectionCoord _ _ (hT.mdifferentiableAt (by simp)) hmem
  have hDT := contMDiffAt_alongCurve_leviCivitaConnection (n := 1) (m := ∞) (k := ∞) (by norm_cast)
    (by norm_cast) (hT.of_le (by norm_num))
  have hdD := TauCeti.Manifold.differentiableAt_sectionCoord _ _ (hDT.mdifferentiableAt (by simp)) hmem
  have hc : MDifferentiableAt 𝓘(ℝ) I (fun s ↦ f s t) 0 :=
    ((contMDiff_proj (TangentSpace I)).contMDiffAt.comp (0 : ℝ) hT).mdifferentiableAt (by simp)
  have h := hm.hasDerivAt_inner_alongCurve hc hdD hd
  have hq := speed_deriv hf h0 ht (by rw [h1]; exact one_ne_zero)
  refine (h.div hq (by simp [h1])).congr_deriv ?_
  -- `D_s D_t S = D_t D_s S + R(S, T) S`
  have hex : ∀ᶠ s in 𝓝 (0 : ℝ),
      alongCurve (∇) (fun s ↦ f s t) (fun s ↦ curveVelocity I (f s) t) s =
        alongCurve (∇) (f s) (fun t ↦ curveVelocity I (fun s ↦ f s t) s) t :=
    mem_of_superset (isOpen_Ioo.mem_nhds h0) fun s hs ↦ exchange hf hs ht
  have hcurv := alongCurve_alongCurve_sub_alongCurve_alongCurve (∇)
    (W := fun s t ↦ curveVelocity I (fun s ↦ f s t) s) (S_smooth hf h0 ht)
  rw [sub_eq_iff_eq_add'] at hcurv
  rw [alongCurve_congr _ (fun s ↦ f s t) _ hex, hcurv, hex.self_of_nhds, h1, Real.sqrt_one,
    inner_add_left, hm.inner_curvatureTensor_eq_neg]
  have hacc : acc I f = fun r ↦ alongCurve (∇) (fun q ↦ f q r)
      (fun q ↦ curveVelocity I (fun s ↦ f s r) q) 0 := funext fun r ↦ acceleration_def _ _ _
  rw [hacc, real_inner_comm (field I f t) ((∇).curvatureTensor (f 0 t) (field I f t)
    (curveVelocity I (f 0) t) (curveVelocity I (f 0) t))]
  rw [show field I f = fun t ↦ curveVelocity I (fun s ↦ f s t) 0 from rfl]
  change ((inner ℝ (alongCurve (∇) (f 0) (fun r ↦ alongCurve (∇) (fun q ↦ f q r)
    (fun q ↦ curveVelocity I (fun s ↦ f s r) q) 0) t) (curveVelocity I (f 0) t) + -_ + _) * 1 -
      _ * (_ / 1)) / 1 ^ 2 = _
  ring

/-! ### The fields along `c = f(0, ·)` up to the ends -/

omit [FiniteDimensional ℝ E] [T2Space M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem field_smooth (hℓ : 0 < ℓ) (hε : 0 < ε) (hf : Smooth I f ε ℓ) :
    ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (f 0 t) (field I f t)) (Icc 0 ℓ) :=
  ((partial_smooth hℓ hf (1, 0)).comp (contMDiff_iff_contDiff.2
    (contDiff_prodMk_right (0 : ℝ))).contMDiffOn fun _ ht ↦ ⟨zero_mem hε, ht⟩).congr fun _ ht ↦
      congrArg (TotalSpace.mk' E (f 0 _)) (partial_s hf (zero_mem hε) ht).symm

/-- The field `A` is differentiable where the family is smooth in a neighbourhood. -/
theorem acc_mdiff {F : ℝ → ℝ → M} {t : ℝ}
    (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t)) :
    MDifferentiableAt 𝓘(ℝ) I.tangent (fun t ↦ TotalSpace.mk' E (F 0 t) (acc I F t)) t := by
  have hswap : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.2 z.1) (t, 0) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) (f := fun z : ℝ × ℝ ↦ (z.2, z.1))
      (g := fun z : ℝ × ℝ ↦ F z.1 z.2) (t, (0 : ℝ)) hF
      (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffAt
  have hc : MDifferentiableAt 𝓘(ℝ) I (F 0) t := by
    have := ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) (f := fun r : ℝ ↦ ((0 : ℝ), r))
      (g := fun z : ℝ × ℝ ↦ F z.1 z.2) t hF
      (contMDiff_iff_contDiff.2 (contDiff_prodMk_right (0 : ℝ))).contMDiffAt
    exact this.mdifferentiableAt (by simp)
  refine (differentiableAt_sectionCoord_iff (F 0) (acc I F) hc
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (F 0 t))).1 ?_
  have h := differentiableAt_sectionCoord_alongCurve (∇) (f := fun r q ↦ F q r)
    (W := fun r q ↦ curveVelocity I (fun q' ↦ F q' r) q) (u := t) (v := 0)
    (hswap.contMDiffAt_curveVelocity_snd (f := fun r q ↦ F q r) (m := 2) (by norm_cast))
  have hacc : acc I F = fun r ↦ alongCurve (∇) (fun q ↦ F q r)
      (fun q ↦ curveVelocity I (fun s ↦ F s r) q) 0 := funext fun r ↦ acceleration_def _ _ _
  rw [hacc]
  exact h

/-- `⟨A, W⟩` is continuous up to the ends. The substitution `t = ℓ(1 - cos u)/2` turns the family
into one that is smooth for all real `u`. -/
theorem acc_continuous (hℓ : 0 < ℓ) (hε : 0 < ε) (hf : Smooth I f ε ℓ)
    {W : ∀ t, TangentSpace I (f 0 t)}
    (hW : ContinuousOn (fun t ↦ TotalSpace.mk' E (f 0 t) (W t)) (Icc 0 ℓ)) :
    ContinuousOn (fun t ↦ (inner ℝ (acc I f t) (W t) : ℝ)) (Icc 0 ℓ) := by
  let θ : ℝ → ℝ := fun u ↦ ℓ * (1 - Real.cos u) / 2
  have hθ : ∀ u, θ u ∈ Icc 0 ℓ := fun u ↦ by
    have h1 := Real.neg_one_le_cos u
    have h2 := Real.cos_le_one u
    constructor
    · simp only [θ]; nlinarith
    · simp only [θ]; nlinarith
  have hθs : ContDiff ℝ ∞ θ := by fun_prop
  let F : ℝ → ℝ → M := fun s u ↦ f s (θ u)
  have hF : ∀ u, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, u) := by
    intro u
    have h : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) (Ioo (-ε) ε ×ˢ univ) :=
      ContMDiffOn.comp (I' := 𝓘(ℝ, ℝ × ℝ)) (f := fun z : ℝ × ℝ ↦ (z.1, θ z.2)) hf
        (contMDiff_iff_contDiff.2 (contDiff_fst.prodMk (hθs.comp contDiff_snd))).contMDiffOn
        fun z hz ↦ ⟨hz.1, hθ z.2⟩
    exact h.contMDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds (zero_mem hε)) univ_mem)
  have hA : Continuous fun u ↦ TotalSpace.mk' E (F 0 u) (acc I F u) :=
    continuous_iff_continuousAt.2 fun u ↦ (acc_mdiff (hF u)).continuousAt
  have hW' : Continuous fun u ↦ TotalSpace.mk' E (F 0 u) (W (θ u)) :=
    hW.comp_continuous hθs.continuous hθ
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hin : Continuous fun u ↦ (inner ℝ (acc I F u) (W (θ u)) : ℝ) :=
    Continuous.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x) (b := F 0) hA hW'
  refine (hin.comp (Real.continuous_arccos.comp
    (by fun_prop : Continuous fun t : ℝ ↦ 1 - 2 * t / ℓ))).continuousOn.congr fun t ht ↦ ?_
  have ht' : θ (Real.arccos (1 - 2 * t / ℓ)) = t := by
    have h1 : 2 * t / ℓ ≤ 2 := by rw [div_le_iff₀ hℓ]; linarith [ht.2]
    have h2 : 0 ≤ 2 * t / ℓ := div_nonneg (by linarith [ht.1]) hℓ.le
    simp only [θ]
    rw [Real.cos_arccos (by linarith) (by linarith)]
    field_simp
    ring
  change _ = (inner ℝ (acc I f (θ (Real.arccos (1 - 2 * t / ℓ))))
    (W (θ (Real.arccos (1 - 2 * t / ℓ)))) : ℝ)
  rw [ht']

end fields

/-! ### The index form -/

variable (I) in
/-- The integrand `⟨V', W'⟩ - R(V, c', c', W)` of the index form. -/
def integrand (c : ℝ → M) (ℓ : ℝ) (V W : ∀ t, TangentSpace I (c t)) (t : ℝ) : ℝ :=
  inner ℝ (alongCurveWithin (∇) c V (Icc 0 ℓ) t) (alongCurveWithin (∇) c W (Icc 0 ℓ) t) -
    inner ℝ ((∇).curvatureTensor (c t) (V t) (curveVelocityWithin I c (Icc 0 ℓ) t)
      (curveVelocityWithin I c (Icc 0 ℓ) t)) (W t)

variable (I) in
/-- The index form `I(V, W)` of `c : [0, ℓ] → M`. -/
def index (c : ℝ → M) (ℓ : ℝ) (V W : ∀ t, TangentSpace I (c t)) : ℝ :=
  ∫ t in (0 : ℝ)..ℓ, integrand I c ℓ V W t

variable (I) in
/-- `V^⊥ = V - ⟨V, c'⟩ c'`. -/
def normal (c : ℝ → M) (ℓ : ℝ) (V : ∀ t, TangentSpace I (c t)) (t : ℝ) : TangentSpace I (c t) :=
  V t - (inner ℝ (V t) (curveVelocityWithin I c (Icc 0 ℓ) t) : ℝ) •
    curveVelocityWithin I c (Icc 0 ℓ) t

section index

variable {c : ℝ → M} {ℓ : ℝ} {V : ∀ t, TangentSpace I (c t)}

omit [T2Space M] in
theorem normal_smooth (hc : IsGeodesicCurveOn I c (Icc 0 ℓ))
    (hV : ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (c t) (V t)) (Icc 0 ℓ)) :
    ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (c t) (normal I c ℓ V t)) (Icc 0 ℓ) := by
  have hT := hc.contMDiffOn_curveVelocityLiftWithin_infty
  have hi : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞
      (fun t ↦ (inner ℝ (V t) (curveVelocityWithin I c (Icc 0 ℓ) t) : ℝ)) (Icc 0 ℓ) :=
    ContMDiffOn.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := c) hV hT
  exact hV.sub_sectionAlong (hi.smul_totalSpace hT)

theorem integrand_continuous (hc : IsGeodesicCurveOn I c (Icc 0 ℓ))
    (hV : ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (c t) (V t)) (Icc 0 ℓ)) :
    ContinuousOn (integrand I c ℓ V V) (Icc 0 ℓ) := by
  have hT := hc.contMDiffOn_curveVelocityLiftWithin_infty
  have hD : ContMDiffOn 𝓘(ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (c t) (alongCurveWithin (∇) c V (Icc 0 ℓ) t)) (Icc 0 ℓ) :=
    contMDiffOn_alongCurveWithin_leviCivitaConnection (m := ∞) (k := ∞) (by simp) (by simp)
      hc.uniqueDiffOn (by simpa using hV)
  have h1 : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t ↦ (inner ℝ (alongCurveWithin (∇) c V (Icc 0 ℓ) t)
      (alongCurveWithin (∇) c V (Icc 0 ℓ) t) : ℝ)) (Icc 0 ℓ) :=
    ContMDiffOn.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := c) hD hD
  have h2 : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t ↦ (inner ℝ ((∇).curvatureTensor (c t) (V t)
      (curveVelocityWithin I c (Icc 0 ℓ) t) (curveVelocityWithin I c (Icc 0 ℓ) t)) (V t) : ℝ))
      (Icc 0 ℓ) :=
    ContMDiffOn.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := c)
      (contMDiffOn_curvatureTensor (∇) le_rfl hV hT hT) hV
  exact h1.continuousOn.sub h2.continuousOn

/-- The square of `(V^⊥)'` is `|V'|² - ⟨V', c'⟩²`, and the curvature term of `V^⊥` is that of `V`. -/
theorem integrand_normal (hc : IsGeodesicCurveOn I c (Icc 0 ℓ))
    (h1 : ∀ t ∈ Icc 0 ℓ, ‖curveVelocityWithin I c (Icc 0 ℓ) t‖ = 1)
    (hV : ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (c t) (V t)) (Icc 0 ℓ)) {t : ℝ}
    (ht : t ∈ Icc 0 ℓ) :
    integrand I c ℓ (normal I c ℓ V) (normal I c ℓ V) t = integrand I c ℓ V V t -
      inner ℝ (alongCurveWithin (∇) c V (Icc 0 ℓ) t) (curveVelocityWithin I c (Icc 0 ℓ) t) ^ 2 := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hu := hc.uniqueDiffOn t ht
  have hmem := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (c t)
  have hT : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun r ↦ TotalSpace.mk' E (c r) (curveVelocityWithin I c (Icc 0 ℓ) r)) (Icc 0 ℓ) t :=
    (hc.contMDiffOn_curveVelocityLiftWithin_infty t ht).mdifferentiableWithinAt (by simp)
  have hVm := (hV t ht).mdifferentiableWithinAt (by simp)
  have hTd := TauCeti.Manifold.differentiableWithinAt_sectionCoord c _ hT hmem
  have hVd := TauCeti.Manifold.differentiableWithinAt_sectionCoord c V hVm hmem
  have hacc : alongCurveWithin (∇) c (curveVelocityWithin I c (Icc 0 ℓ)) (Icc 0 ℓ) t = 0 :=
    hc.accelerationWithin_eq_zero t ht
  have hi := hm.hasDerivWithinAt_inner_alongCurveWithin (hc.mdifferentiableOn t ht) hVd hTd
  rw [hacc, inner_zero_right, add_zero] at hi
  have hsm := TauCeti.Manifold.differentiableWithinAt_sectionCoord c _
    (hi.differentiableWithinAt.mdifferentiableWithinAt.smul_totalSpace hT) hmem
  have hD : alongCurveWithin (∇) c (normal I c ℓ V) (Icc 0 ℓ) t =
      alongCurveWithin (∇) c V (Icc 0 ℓ) t -
        (inner ℝ (alongCurveWithin (∇) c V (Icc 0 ℓ) t) (curveVelocityWithin I c (Icc 0 ℓ) t) : ℝ) •
          curveVelocityWithin I c (Icc 0 ℓ) t := by
    refine (alongCurveWithin_sub _ c V _ _ hVd hsm).trans ?_
    rw [alongCurveWithin_smul _ c _ _ _ hi.differentiableWithinAt hTd, hacc, smul_zero, add_zero,
      hi.derivWithin hu]
  have hself : (inner ℝ (curveVelocityWithin I c (Icc 0 ℓ) t)
      (curveVelocityWithin I c (Icc 0 ℓ) t) : ℝ) = 1 := by
    rw [real_inner_self_eq_norm_sq, h1 t ht, one_pow]
  rw [integrand, integrand, hD, normal, hm.inner_curvatureTensor_sub_smul]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, hself]
  rw [real_inner_comm (alongCurveWithin (∇) c V (Icc 0 ℓ) t) (curveVelocityWithin I c (Icc 0 ℓ) t)]
  ring

end index

/-! ### Steps 1 and 2: the two derivatives of the length -/

/-- The length of `f(s, ·)`. -/
def len (I : ModelWithCorners ℝ E H) (f : ℝ → ℝ → M)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (ℓ s : ℝ) : ℝ :=
  (pathELength I (f s) 0 ℓ).toReal

/-- **Steps 1 and 2.** The first derivative of the length is `⟨V, c'⟩` between the ends. The second
derivative is the index form of `V^⊥` and `⟨A, c'⟩` between the ends. -/
theorem variations {f : ℝ → ℝ → M} {ε ℓ : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε) (hf : Smooth I f ε ℓ)
    (hc : IsGeodesicCurveOn I (f 0) (Icc 0 ℓ))
    (h1 : ∀ t ∈ Icc 0 ℓ, ‖curveVelocityWithin I (f 0) (Icc 0 ℓ) t‖ = 1) :
    HasDerivAt (len I f ℓ)
      (inner ℝ (field I f ℓ) (curveVelocityWithin I (f 0) (Icc 0 ℓ) ℓ) -
        inner ℝ (field I f 0) (curveVelocityWithin I (f 0) (Icc 0 ℓ) 0)) 0 ∧
    (∀ᶠ s in 𝓝 0, DifferentiableAt ℝ (len I f ℓ) s) ∧
    HasDerivAt (deriv (len I f ℓ))
      (index I (f 0) ℓ (normal I (f 0) ℓ (field I f)) (normal I (f 0) ℓ (field I f)) +
        (inner ℝ (acc I f ℓ) (curveVelocityWithin I (f 0) (Icc 0 ℓ) ℓ) -
          inner ℝ (acc I f 0) (curveVelocityWithin I (f 0) (Icc 0 ℓ) 0))) 0 := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hone : ∀ t ∈ Icc 0 ℓ, speedSq I f ℓ (0, t) = 1 := fun t ht ↦ by
    rw [speedSq, real_inner_self_eq_norm_sq, h1 t ht, one_pow]
  -- for small `|s|` the velocity `T` is not zero
  obtain ⟨δ, hδ, hδε, hpos⟩ := tube hε (speedSq_smooth hℓ hf).continuousOn isOpen_Ioi
    (fun t ht ↦ by rw [hone t ht]; exact mem_Ioi.2 (one_pos (α := ℝ)))
  replace hf : Smooth I f δ ℓ :=
    hf.mono (prod_mono_left (Ioo_subset_Ioo (neg_le_neg hδε) hδε))
  have h0 := zero_mem hδ
  have hII : Ioo 0 ℓ ⊆ Icc 0 ℓ := Ioo_subset_Icc_self
  have hg : ContDiffOn ℝ ∞ (fun z ↦ √(speedSq I f ℓ z)) (Ioo (-δ) δ ×ˢ Icc 0 ℓ) :=
    (speedSq_smooth hℓ hf).sqrt fun z hz ↦ (hpos z.1 hz.1 z.2 hz.2).ne'
  obtain ⟨g₁, hg₁, hd₁, hi₁⟩ := param hℓ hg
  obtain ⟨g₂, hg₂, hd₂, hi₂⟩ := param hℓ hg₁
  have hL : ∀ s ∈ Ioo (-δ) δ, HasDerivAt (len I f ℓ) (∫ t in (0 : ℝ)..ℓ, g₁ (s, t)) s :=
    fun s hs ↦ (hi₁ s hs).congr_of_eventuallyEq
      (mem_of_superset (isOpen_Ioo.mem_nhds hs) fun r hr ↦ length_eq hℓ hf hr)
  have hcont : ∀ {k : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ k (Ioo (-δ) δ ×ˢ Icc 0 ℓ) →
      IntervalIntegrable (fun t ↦ k (0, t)) volume 0 ℓ := fun hk ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hℓ.le]
    exact hk.continuousOn.comp (by fun_prop) fun t ht ↦ ⟨h0, ht⟩
  -- the pointwise derivatives at interior parameters
  have he₁ : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo 0 ℓ, g₁ (s, t) =
      inner ℝ (alongCurve (∇) (fun s ↦ f s t) (fun s ↦ curveVelocity I (f s) t) s)
        (curveVelocity I (f s) t) / √(speedSq I f ℓ (s, t)) := fun s hs t ht ↦
    (hd₁ s hs t (hII ht)).unique (speed_deriv hf hs ht (hpos s hs t (hII ht)).ne')
  have he₂ := fun t (ht : t ∈ Ioo 0 ℓ) ↦ (hd₂ 0 h0 t (hII ht)).unique
    ((speed_deriv_two hf hδ ht (hone t (hII ht))).congr_of_eventuallyEq
      (mem_of_superset (isOpen_Ioo.mem_nhds h0) fun s hs ↦ he₁ s hs t ht))
  -- the fields along `c`
  have hV := field_smooth hℓ hδ hf
  have hT := hc.contMDiffOn_curveVelocityLiftWithin_infty
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hvel : ∀ t ∈ Ioo 0 ℓ, curveVelocityWithin I (f 0) (Icc 0 ℓ) t = curveVelocity I (f 0) t :=
    fun t ht ↦ curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
  have hwithin : ∀ (W : ∀ t, TangentSpace I (f 0 t)), ∀ t ∈ Ioo 0 ℓ,
      alongCurveWithin (∇) (f 0) W (Icc 0 ℓ) t = alongCurve (∇) (f 0) W t :=
    fun W t ht ↦ alongCurveWithin_of_mem_nhds _ _ _ (Icc_mem_nhds ht.1 ht.2)
  have hrule : ∀ (W : ∀ t, TangentSpace I (f 0 t)), ∀ t ∈ Ioo 0 ℓ,
      MDifferentiableAt 𝓘(ℝ) I.tangent (fun t ↦ TotalSpace.mk' E (f 0 t) (W t)) t →
      HasDerivAt (fun t ↦ (inner ℝ (W t) (curveVelocityWithin I (f 0) (Icc 0 ℓ) t) : ℝ))
        (inner ℝ (alongCurve (∇) (f 0) W t) (curveVelocity I (f 0) t)) t := by
    intro W t ht hW
    have hmem := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (f 0 t)
    have hT' : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
        (fun r ↦ TotalSpace.mk' E (f 0 r) (curveVelocityWithin I (f 0) (Icc 0 ℓ) r)) (Icc 0 ℓ) t :=
      (hT t (hII ht)).mdifferentiableWithinAt (by simp)
    have h := hm.hasDerivWithinAt_inner_alongCurveWithin (hc.mdifferentiableOn t (hII ht))
      (TauCeti.Manifold.differentiableWithinAt_sectionCoord (f 0) W hW.mdifferentiableWithinAt hmem)
      (TauCeti.Manifold.differentiableWithinAt_sectionCoord (f 0) _ hT' hmem)
    have hacc : alongCurveWithin (∇) (f 0) (curveVelocityWithin I (f 0) (Icc 0 ℓ)) (Icc 0 ℓ) t = 0 :=
      hc.accelerationWithin_eq_zero t (hII ht)
    rw [hacc, inner_zero_right, add_zero, hwithin W t ht, hvel t ht] at h
    exact h.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨?_, mem_of_superset (isOpen_Ioo.mem_nhds h0) fun s hs ↦ (hL s hs).differentiableAt, ?_⟩
  · -- Step 1: at `s = 0` the derivative is `⟨V', c'⟩ = ⟨V, c'⟩'`
    refine (hL 0 h0).congr_deriv ?_
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hℓ.le
      (f := fun t ↦ inner ℝ (field I f t) (curveVelocityWithin I (f 0) (Icc 0 ℓ) t))
      (ContinuousOn.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x) (b := f 0)
        hV.continuousOn hT.continuousOn) (fun t ht ↦ ?_) (hcont hg₁)
    refine (hrule (field I f) t ht ((hV.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt
      (by simp))).congr_deriv ?_
    rw [he₁ 0 h0 t ht, exchange hf h0 ht, hone t (hII ht), Real.sqrt_one, div_one]
    rfl
  · -- Step 2
    have hd : HasDerivAt (deriv (len I f ℓ)) (∫ t in (0 : ℝ)..ℓ, g₂ (0, t)) 0 :=
      (hi₂ 0 h0).congr_of_eventuallyEq
        (mem_of_superset (isOpen_Ioo.mem_nhds h0) fun s hs ↦ (hL s hs).deriv)
    refine hd.congr_deriv ?_
    have hint : IntervalIntegrable (integrand I (f 0) ℓ (normal I (f 0) ℓ (field I f))
        (normal I (f 0) ℓ (field I f))) volume 0 ℓ := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hℓ.le]
      exact integrand_continuous hc (normal_smooth hc hV)
    have hbd := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hℓ.le
      (f := fun t ↦ inner ℝ (acc I f t) (curveVelocityWithin I (f 0) (Icc 0 ℓ) t))
      (f' := fun t ↦ g₂ (0, t) - integrand I (f 0) ℓ (normal I (f 0) ℓ (field I f))
        (normal I (f 0) ℓ (field I f)) t)
      (acc_continuous hℓ hδ hf hT.continuousOn) (fun t ht ↦ by
        refine (hrule (acc I f) t ht (acc_mdiff (smoothAt hf h0 ht))).congr_deriv ?_
        rw [he₂ t ht, integrand_normal hc h1 hV (hII ht), integrand, hwithin _ t ht, hvel t ht]
        ring) ((hcont hg₂).sub hint)
    rw [intervalIntegral.integral_sub (hcont hg₂) hint] at hbd
    rw [← hbd, index]
    ring

/-! ### Step 3: minimal geodesics -/

theorem second_test {L : ℝ → ℝ} {a : ℝ} (hmin : IsLocalMin L 0) (hL : ContinuousAt L 0)
    (h : HasDerivAt (deriv L) a 0) : 0 ≤ a := by
  by_contra! ha
  have hmax := isLocalMax_of_deriv_deriv_neg (by rwa [h.deriv]) hmin.deriv_eq_zero hL
  have hconst : L =ᶠ[𝓝 0] fun _ ↦ L 0 := by
    filter_upwards [hmin, hmax] with s h1 h2 using le_antisymm h2 h1
  have := h.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    (hconst.deriv.trans (by simp)))
  exact ha.ne this

/-- If the length of a variation is minimal at `s = 0`, the variation field is perpendicular to `c'`
and `A` vanishes at the ends, then `I(V, V) = L''(0) ≥ 0`. -/
theorem index_nonneg {f : ℝ → ℝ → M} {c : ℝ → M} {ε ℓ : ℝ} (hℓ : 0 < ℓ) (hε : 0 < ε)
    (hf : Smooth I f ε ℓ) (hf0 : f 0 = c) (hc : IsGeodesicCurveOn I c (Icc 0 ℓ))
    (h1 : ∀ t ∈ Icc 0 ℓ, ‖curveVelocityWithin I c (Icc 0 ℓ) t‖ = 1)
    {V : ∀ t, TangentSpace I (c t)}
    (hV : ∀ t, TotalSpace.mk' E (f 0 t) (field I f t) = TotalSpace.mk' E (c t) (V t))
    (hperp : ∀ t ∈ Icc 0 ℓ, inner ℝ (V t) (curveVelocityWithin I c (Icc 0 ℓ) t) = 0)
    (hA0 : acc I f 0 = 0) (hAℓ : acc I f ℓ = 0) (hmin : IsLocalMin (len I f ℓ) 0) :
    0 ≤ index I c ℓ V V := by
  subst hf0
  obtain rfl : field I f = V := funext fun t ↦ eq_of_heq (TotalSpace.ext_iff.mp (hV t)).2
  obtain ⟨h2, -, h3⟩ := variations hℓ hε hf hc h1
  have h4 := second_test hmin h2.continuousAt h3
  rw [hA0, hAℓ, inner_zero_left, inner_zero_left, sub_zero, add_zero] at h4
  refine h4.trans_eq (intervalIntegral.integral_congr fun t ht ↦ ?_)
  rw [uIcc_of_le hℓ.le] at ht
  have hn : ∀ r ∈ Icc 0 ℓ, normal I (f 0) ℓ (field I f) r = field I f r := fun r hr ↦ by
    rw [normal, hperp r hr, zero_smul, sub_zero]
  have hD : alongCurveWithin (∇) (f 0) (normal I (f 0) ℓ (field I f)) (Icc 0 ℓ) t =
      alongCurveWithin (∇) (f 0) (field I f) (Icc 0 ℓ) t :=
    alongCurveWithin_congr _ _ _ (mem_of_superset self_mem_nhdsWithin hn) (hn t ht)
  simp only [integrand, hD, hn t ht]

/-- **geo.riemannian.second-variation.proof.** Let `c : [0, ℓ] → M` be a geodesic of speed `1`, and
let `f : (-δ, δ) × [0, ℓ] → M` be smooth with `f(0, ·) = c`. With `V = ∂_s f(0, ·)` and
`A = D_s ∂_s f(0, ·)`, the length `L(s)` of `f(s, ·)` satisfies (a) `L'(0) = ⟨V, c'⟩|_0^ℓ` and
(b) `L''(0) = I(V^⊥, V^⊥) + ⟨A, c'⟩|_0^ℓ`. (c) If `c` is minimal, then `I(V, V) ≥ 0` for each
smooth `V` along `c` that is perpendicular to `c'` and vanishes at the ends. -/
theorem main {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {c : ℝ → M} {ℓ : ℝ} (hℓ : 0 < ℓ) (hc : IsGeodesicCurveOn I c (Icc 0 ℓ))
    (h1 : ∀ t ∈ Icc 0 ℓ, ‖curveVelocityWithin I c (Icc 0 ℓ) t‖ = 1) :
    (∀ (f : ℝ → ℝ → M) (δ : ℝ), 0 < δ →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ f z.1 z.2) (Ioo (-δ) δ ×ˢ Icc 0 ℓ) → f 0 = c →
      HasDerivAt (fun s ↦ (pathELength I (f s) 0 ℓ).toReal)
        (inner ℝ (curveVelocity I (fun s ↦ f s ℓ) 0) (curveVelocityWithin I (f 0) (Icc 0 ℓ) ℓ) -
          inner ℝ (curveVelocity I (fun s ↦ f s 0) 0) (curveVelocityWithin I (f 0) (Icc 0 ℓ) 0)) 0 ∧
      (∀ᶠ s in 𝓝 0, DifferentiableAt ℝ (fun s ↦ (pathELength I (f s) 0 ℓ).toReal) s) ∧
      HasDerivAt (deriv fun s ↦ (pathELength I (f s) 0 ℓ).toReal)
        (index I (f 0) ℓ (normal I (f 0) ℓ fun t ↦ curveVelocity I (fun s ↦ f s t) 0)
            (normal I (f 0) ℓ fun t ↦ curveVelocity I (fun s ↦ f s t) 0) +
          (inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ f s ℓ) 0)
              (curveVelocityWithin I (f 0) (Icc 0 ℓ) ℓ) -
            inner ℝ (acceleration (leviCivitaConnection I M) (fun s ↦ f s 0) 0)
              (curveVelocityWithin I (f 0) (Icc 0 ℓ) 0))) 0) ∧
    (pathELength I c 0 ℓ = edist (c 0) (c ℓ) → ∀ V : ∀ t, TangentSpace I (c t),
      ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (c t) (V t)) (Icc 0 ℓ) →
      (∀ t ∈ Icc 0 ℓ, inner ℝ (V t) (curveVelocityWithin I c (Icc 0 ℓ) t) = 0) →
      V 0 = 0 → V ℓ = 0 → 0 ≤ index I c ℓ V V) := by
  refine ⟨fun f δ hδ hf he ↦ ?_, fun hmin V hV hperp hV0 hVℓ ↦ ?_⟩
  · subst he
    exact variations hℓ hδ hf hc h1
  -- the variation `f(s, t) = exp_{c(t)}(s V(t))`
  have hf0 : exponentialVariation I c V 0 = c := exponentialVariation_zero c V
  obtain ⟨δ, hδ, -, hdom⟩ := tube one_pos (φ := fun z : ℝ × ℝ ↦ TotalSpace.mk' E (c z.2) (z.1 • V z.2))
    (ℓ := ℓ) (by
      have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
          (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (c z.2) (V z.2)) (Ioo (-1) 1 ×ˢ Icc 0 ℓ) :=
        ContMDiffOn.comp (I' := 𝓘(ℝ)) (f := fun z : ℝ × ℝ ↦ z.2) hV
          (contMDiff_iff_contDiff.2 contDiff_snd).contMDiffOn fun z hz ↦ hz.2
      exact (ContMDiffOn.smul_totalSpace (a := fun z : ℝ × ℝ ↦ z.1)
        (contMDiff_iff_contDiff.2 contDiff_fst).contMDiffOn h2).continuousOn)
    (isOpen_setOfPred_mem_expDomain (I := I) (M := M)) fun t _ ↦ by
      simp
  have hf : Smooth I (exponentialVariation I c V) δ ℓ :=
    (contMDiffOn_exponentialVariation c V hV).mono fun z hz ↦ ⟨hz.2, hdom z.1 hz.1 z.2 hz.2⟩
  -- its curves have the ends `c(0)` and `c(ℓ)`, so they are not shorter than `c`
  have hend : ∀ s t, V t = 0 → exponentialVariation I c V s t = c t := fun s t h ↦ by
    rw [exponentialVariation_apply, h, smul_zero, riemannianExp_zero]
  refine index_nonneg hℓ hδ hf hf0 hc h1 (fun t ↦ ?_) hperp
    (acceleration_exponentialVariation_zero c V 0) (acceleration_exponentialVariation_zero c V ℓ) ?_
  · exact TotalSpace.ext_iff.mpr ⟨congrFun hf0 t,
      heq_of_eq (variationField_exponentialVariation c V t)⟩
  · filter_upwards [isOpen_Ioo.mem_nhds (zero_mem hδ)] with s hs
    have hsm : ContMDiffOn 𝓘(ℝ) I 1 (exponentialVariation I c V s) (Icc 0 ℓ) :=
      (ContMDiffOn.comp (I' := 𝓘(ℝ, ℝ × ℝ)) (f := fun t : ℝ ↦ (s, t))
        (g := fun z : ℝ × ℝ ↦ exponentialVariation I c V z.1 z.2) hf
        (contMDiff_iff_contDiff.2 (contDiff_prodMk_right s)).contMDiffOn
        fun t ht ↦ ⟨hs, ht⟩).of_le (by simp)
    refine ENNReal.toReal_mono (length_ne_top hℓ hf hs) ?_
    rw [hf0, hmin, ← hend s 0 hV0, ← hend s ℓ hVℓ]
    exact IsRiemannianManifold.edist_le_pathELength hsm hℓ.le

end Arche.Lessons.Riemannian.SecondVariation

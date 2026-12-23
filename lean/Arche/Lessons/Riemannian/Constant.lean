import Arche.Lessons.Riemannian.Geodesics
import Arche.Lessons.Riemannian.Jacobi
import Arche.Lessons.Riemannian.Sectional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Constant curvature determines the metric locally

The certificate solves the Jacobi equation, reads the metric in the chart `exp_p` and compares two
manifolds of the same constant curvature.
-/

open Bundle CovariantDerivative Filter Function Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Arche.Lessons.Riemannian.Constant

/-! ### The function `s_κ` -/

/-- `s_κ`: the solution of `s'' + κ s = 0` with `s(0) = 0`, `s'(0) = 1`. -/
def sn (κ t : ℝ) : ℝ :=
  if 0 < κ then Real.sin (√κ * t) / √κ else if κ < 0 then Real.sinh (√(-κ) * t) / √(-κ) else t

/-- The derivative of `s_κ`. -/
def cn (κ t : ℝ) : ℝ :=
  if 0 < κ then Real.cos (√κ * t) else if κ < 0 then Real.cosh (√(-κ) * t) else 1

theorem sn_zero (κ : ℝ) : sn κ 0 = 0 := by simp [sn]

theorem cn_zero (κ : ℝ) : cn κ 0 = 1 := by simp [cn]

theorem sn_deriv (κ t : ℝ) : HasDerivAt (sn κ) (cn κ t) t := by
  unfold sn cn
  rcases lt_trichotomy κ 0 with h | rfl | h
  · have h1 : √(-κ) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 h)).ne'
    simp only [not_lt.2 h.le, h, ite_true, ite_false]
    refine ((((hasDerivAt_id t).const_mul √(-κ)).sinh).div_const _).congr_deriv ?_
    simp only [id]
    field_simp
  · simpa using! hasDerivAt_id t
  · have h1 : √κ ≠ 0 := (Real.sqrt_pos.2 h).ne'
    simp only [h, ite_true]
    refine ((((hasDerivAt_id t).const_mul √κ).sin).div_const _).congr_deriv ?_
    simp only [id]
    field_simp

theorem cn_deriv (κ t : ℝ) : HasDerivAt (cn κ) (-(κ * sn κ t)) t := by
  unfold sn cn
  rcases lt_trichotomy κ 0 with h | rfl | h
  · have h1 : √(-κ) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.2 h)).ne'
    have h2 : √(-κ) ^ 2 = -κ := Real.sq_sqrt (neg_pos.2 h).le
    simp only [not_lt.2 h.le, h, ite_true, ite_false]
    refine (((hasDerivAt_id t).const_mul √(-κ)).cosh).congr_deriv ?_
    simp only [id]
    field_simp
    rw [h2]
    ring
  · simpa using hasDerivAt_const t (1 : ℝ)
  · have h1 : √κ ≠ 0 := (Real.sqrt_pos.2 h).ne'
    have h2 : √κ ^ 2 = κ := Real.sq_sqrt h.le
    simp only [h, ite_true]
    refine (((hasDerivAt_id t).const_mul √κ).cos).congr_deriv ?_
    simp only [id]
    field_simp
    rw [h2]
    ring

theorem sn_smooth (κ : ℝ) : ContDiff ℝ 2 (sn κ) := by
  have h1 : deriv (sn κ) = cn κ := funext fun t ↦ (sn_deriv κ t).deriv
  have h2 : deriv (cn κ) = fun t ↦ -(κ * sn κ t) := funext fun t ↦ (cn_deriv κ t).deriv
  have h3 : Continuous (sn κ) := continuous_iff_continuousAt.2 fun t ↦ (sn_deriv κ t).continuousAt
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv, h1]
  refine ⟨fun t ↦ (sn_deriv κ t).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv, h2]
  exact ⟨fun t ↦ (cn_deriv κ t).differentiableAt, (continuous_const.mul h3).neg⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "∇" => leviCivitaConnection I M

variable (I M) in
/-- All sectional curvatures `R(x, y, y, x) / (|x|²|y|² - ⟨x, y⟩²)` are equal to `κ`. -/
def ConstantCurvature (κ : ℝ) : Prop :=
  ∀ (p : M) (x y : TangentSpace I p), LinearIndependent ℝ ![x, y] →
    inner ℝ ((∇).curvatureTensor p x y y) x / (‖x‖ ^ 2 * ‖y‖ ^ 2 - inner ℝ x y ^ 2) = κ

omit [I.Boundaryless] in
/-- The curvature tensor has the symmetries that the theorem on sectional curvatures needs. -/
theorem isCurvatureForm (p : M) : Sectional.IsCurvatureForm
    fun x y z w : TangentSpace I p ↦ (inner ℝ ((∇).curvatureTensor p x y z) w : ℝ) := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  refine ⟨fun y z w ↦ ⟨fun a b ↦ ?_, fun c a ↦ ?_⟩, fun x z w ↦ ⟨fun a b ↦ ?_, fun c a ↦ ?_⟩,
    fun x y w ↦ ⟨fun a b ↦ ?_, fun c a ↦ ?_⟩, fun x y z ↦ ⟨fun a b ↦ ?_, fun c a ↦ ?_⟩,
    fun x y z w ↦ ?_, fun x y z w ↦ ?_, fun x y z w ↦ ?_⟩
  · simp [inner_add_left]
  · simp [inner_smul_left]
  · simp [inner_add_left]
  · simp [inner_smul_left]
  · simp [inner_add_left]
  · simp [inner_smul_left]
  · simp [inner_add_right]
  · simp [inner_smul_right]
  · rw [curvatureTensor_antisymm]
    simp
  · rw [hm.inner_curvatureTensor_eq_neg, real_inner_comm]
  · rw [← inner_add_left, ← inner_add_left, CovariantDerivative.curvatureTensor_cyclic_eq_zero
      (torsion_leviCivitaConnection_eq_zero I), inner_zero_left]

omit [I.Boundaryless] in
/-- `R(e, v)v = κ e` for `|v| = 1` and `e ⟂ v`, by (c) of the theorem on sectional curvatures. -/
theorem curvature_normal {κ : ℝ} (hκ : ConstantCurvature I M κ) {p : M} {e v : TangentSpace I p}
    (hv : ‖v‖ = 1) (he : inner ℝ e v = 0) : (∇).curvatureTensor p e v v = κ • e := by
  have hR := isCurvatureForm (I := I) p
  have h := (Sectional.sectional hR).2.2.2 κ fun x y ↦ by
    by_cases hd : ‖x‖ ^ 2 * ‖y‖ ^ 2 - (inner ℝ x y : ℝ) ^ 2 = 0
    · -- `x` and `y` are linearly dependent
      rw [hd, mul_zero]
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      rcases eq_or_ne y 0 with rfl | hy
      · simp
      have h1 : ‖(inner ℝ x y : ℝ)‖ = ‖x‖ * ‖y‖ := by
        rw [Real.norm_eq_abs, ← abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y)),
          ← sq_eq_sq_iff_abs_eq_abs]
        linarith [mul_pow ‖x‖ ‖y‖ 2]
      obtain ⟨r, -, rfl⟩ := (norm_inner_eq_norm_iff hx hy).1 h1
      simp [curvatureTensor_self]
    · have hli : LinearIndependent ℝ ![x, y] := by
        rw [LinearIndependent.pair_iff]
        intro a b hab
        by_contra hne
        apply hd
        have e1 : a * ‖x‖ ^ 2 + b * inner ℝ x y = 0 := by
          have := congrArg (fun z ↦ (inner ℝ x z : ℝ)) hab
          simpa [inner_add_right, inner_smul_right] using this
        have e2 : a * inner ℝ x y + b * ‖y‖ ^ 2 = 0 := by
          have := congrArg (fun z ↦ (inner ℝ z y : ℝ)) hab
          simpa [inner_add_left, inner_smul_left] using this
        rcases not_and_or.1 hne with ha | hb
        · refine (mul_eq_zero.1 (?_ : a * _ = 0)).resolve_left ha
          linear_combination ‖y‖ ^ 2 * e1 - inner ℝ x y * e2
        · refine (mul_eq_zero.1 (?_ : b * _ = 0)).resolve_left hb
          linear_combination ‖x‖ ^ 2 * e2 - inner ℝ x y * e1
      exact (div_eq_iff hd).1 (hκ p x y hli)
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [h e v v w, real_inner_self_eq_norm_sq, hv, he, inner_smul_left]
  simp

/-! ### Step 1: the Jacobi fields -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem inner_of_mk {x y : M} {a b : TangentSpace I x} {a' b' : TangentSpace I y}
    (ha : TotalSpace.mk' E x a = TotalSpace.mk' E y a')
    (hb : TotalSpace.mk' E x b = TotalSpace.mk' E y b') : (inner ℝ a b : ℝ) = inner ℝ a' b' := by
  obtain rfl : x = y := congrArg TotalSpace.proj ha
  rw [Jacobi.mk_inj ha, Jacobi.mk_inj hb]

omit [I.Boundaryless] in
/-- **Step 1**: along a geodesic of speed `1`, the field `s_κ E` is a Jacobi field for each parallel
`E ⟂ c'`; its initial data are `0` and `E(0)`. -/
theorem jacobi_field {κ : ℝ} (hκ : ConstantCurvature I M κ) {c : ℝ → M} {T : ℝ} (hT : 0 < T)
    (hc : IsGeodesicCurveOn I c (Icc 0 T))
    (h1 : ∀ t ∈ Icc 0 T, ‖curveVelocityWithin I c (Icc 0 T) t‖ = 1)
    {P : ∀ t, TangentSpace I (c t)}
    (hP : ∀ t ∈ Icc 0 T, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (c t) (P t)) t ∧
      alongCurve (∇) c P t = 0)
    (hperp : inner ℝ (P 0) (curveVelocityWithin I c (Icc 0 T) 0) = 0) :
    IsJacobiFieldOn I c (fun t ↦ sn κ t • P t) (Icc 0 T) ∧
      alongCurveWithin (∇) c (fun t ↦ sn κ t • P t) (Icc 0 T) 0 = P 0 := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hmem := fun t ↦ FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (c t)
  have hPm : ∀ t ∈ Icc 0 T, MDifferentiableAt 𝓘(ℝ) I.tangent
      (fun t ↦ TotalSpace.mk' E (c t) (P t)) t := fun t ht ↦ (hP t ht).1.mdifferentiableAt (by simp)
  have hPd := fun t ht ↦ TauCeti.Manifold.differentiableAt_sectionCoord c P (hPm t ht) (hmem t)
  have hDP : ∀ t ∈ Icc 0 T, alongCurveWithin (∇) c P (Icc 0 T) t = 0 := fun t ht ↦ by
    have hcm : MDifferentiableAt 𝓘(ℝ) I c t :=
      ((contMDiff_proj (TangentSpace I)).contMDiffAt.comp t (hP t ht).1).mdifferentiableAt (by simp)
    rw [alongCurveWithin_eq_alongCurve _ _ _ (hc.uniqueDiffOn t ht) hcm (hPd t ht), (hP t ht).2]
  have hvd : ∀ t ∈ Icc 0 T, MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun r ↦ TotalSpace.mk' E (c r) (curveVelocityWithin I c (Icc 0 T) r)) (Icc 0 T) t :=
    fun t ht ↦ (hc.contMDiffOn_curveVelocityLiftWithin_infty t ht).mdifferentiableWithinAt (by simp)
  -- the parallel field `E` is perpendicular to the parallel field `c'`
  have hE : ∀ t ∈ Icc 0 T, inner ℝ (P t) (curveVelocityWithin I c (Icc 0 T) t) = 0 := by
    intro t ht
    refine Eq.trans ?_ hperp
    refine (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun t ↦ inner ℝ (P t) (curveVelocityWithin I c (Icc 0 T) t)) ?_ ?_ ht h0
    all_goals
      intro r hr
      have h := hm.hasDerivWithinAt_inner_alongCurveWithin (hc.mdifferentiableOn r hr)
        (hPd r hr).differentiableWithinAt
        (TauCeti.Manifold.differentiableWithinAt_sectionCoord c _ (hvd r hr) (hmem r))
      have hacc : alongCurveWithin (∇) c (curveVelocityWithin I c (Icc 0 T)) (Icc 0 T) r = 0 :=
        hc.accelerationWithin_eq_zero r hr
      rw [hDP r hr, hacc, inner_zero_left, inner_zero_right, add_zero] at h
    · exact h.differentiableWithinAt
    · simpa using h.hasFDerivWithinAt.fderivWithin (hc.uniqueDiffOn r hr)
  have hrule : ∀ {φ φ' : ℝ → ℝ}, (∀ t, HasDerivAt φ (φ' t) t) → ∀ t ∈ Icc 0 T,
      alongCurveWithin (∇) c (fun t ↦ φ t • P t) (Icc 0 T) t = φ' t • P t := fun hφ t ht ↦ by
    rw [alongCurveWithin_smul _ c P _ _ (hφ t).differentiableAt.differentiableWithinAt
      (hPd t ht).differentiableWithinAt, hDP t ht, smul_zero, add_zero,
      (hφ t).hasDerivWithinAt.derivWithin (hc.uniqueDiffOn t ht)]
  refine ⟨⟨hc, ?_, fun t ht ↦ ?_⟩, ?_⟩
  · exact ContMDiffOn.smul_totalSpace (contMDiff_iff_contDiff.2 (sn_smooth κ)).contMDiffOn
      fun t ht ↦ ((hP t ht).1.of_le (by simp)).contMDiffWithinAt
  · rw [alongCurveWithin_congr _ _ _ (mem_of_superset self_mem_nhdsWithin (hrule (sn_deriv κ)))
      (hrule (sn_deriv κ) t ht), hrule (cn_deriv κ) t ht]
    simp only [map_smul, LinearMap.smul_apply]
    rw [curvature_normal hκ (h1 t ht) (hE t ht), smul_smul, ← add_smul]
    convert zero_smul ℝ _
    ring
  · rw [hrule (sn_deriv κ) 0 h0, cn_zero, one_smul]

/-! ### Step 2: the metric in the chart -/

/-- The inner products of the vectors `d(exp_p)_{tu}(w)` with `w ⟂ u`, along a geodesic. -/
theorem metric_normal {κ : ℝ} (hκ : ConstantCurvature I M κ) {c : ℝ → M} {U : Set ℝ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (h0 : (0 : ℝ) ∈ U) (hc : IsGeodesicCurveOn I c U)
    (h1 : ‖curveVelocityWithin I c U 0‖ = 1) {T : ℝ} (hT : 0 < T) (hTU : T ∈ U)
    {w z : TangentSpace I (c 0)} (hw : inner ℝ w (curveVelocityWithin I c U 0) = 0)
    (hz : inner ℝ z (curveVelocityWithin I c U 0) = 0) :
    T ^ 2 * inner ℝ
      (mfderiv 𝓘(ℝ, TangentSpace I (c 0)) I (riemannianExp I M (c 0))
        (T • curveVelocityWithin I c U 0) w)
      (mfderiv 𝓘(ℝ, TangentSpace I (c 0)) I (riemannianExp I M (c 0))
        (T • curveVelocityWithin I c U 0) z) = sn κ T ^ 2 * inner ℝ w z := by
  have hsub : Icc 0 T ⊆ U := hUc.ordConnected.out h0 hTU
  have hud : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hcT := hc.mono hud hsub
  have h0T : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hTT : T ∈ Icc 0 T := right_mem_Icc.2 hT.le
  have hv0 : curveVelocityWithin I c (Icc 0 T) 0 = curveVelocityWithin I c U 0 :=
    curveVelocityWithin_subset hsub (hud 0 h0T) (hc.mdifferentiableOn 0 h0)
  have hspeed : ∀ t ∈ Icc 0 T, ‖curveVelocityWithin I c (Icc 0 T) t‖ = 1 := fun t ht ↦ by
    rw [Exponential.speed_constant hcT ordConnected_Icc ht h0T, hv0, h1]
  obtain ⟨P, hP0, hP, hin⟩ := hc.exists_parallel_inner_eq (by rwa [hU.interior_eq]) h0T ![w, z]
  have key : ∀ i, inner ℝ (P i 0) (curveVelocityWithin I c U 0) = 0 →
      TotalSpace.mk' E (c T) (sn κ T • P i T) =
        TotalSpace.mk' E (riemannianExp I M (c 0) (T • curveVelocityWithin I c U 0))
          (mfderiv 𝓘(ℝ, TangentSpace I (c 0)) I (riemannianExp I M (c 0))
            (T • curveVelocityWithin I c U 0) (T • P i 0)) := fun i hi ↦ by
    obtain ⟨hJ, hJ'⟩ := jacobi_field hκ hT hcT hspeed (hP i) (by rw [hv0, hi])
    have h := Jacobi.exp_formula ordConnected_Icc.isPreconnected h0T hJ
      (by simp only [sn_zero, zero_smul]) hTT
    rwa [hJ', hv0] at h
  have e0 : P 0 0 = w := hP0 0
  have e1 : P 1 0 = z := hP0 1
  have h := inner_of_mk (key 0 (by rw [e0, hw])) (key 1 (by rw [e1, hz]))
  have hPin : (inner ℝ (P 0 T) (P 1 T) : ℝ) = inner ℝ w z := hin T hTT 0 1
  rw [real_inner_smul_left, real_inner_smul_right, hPin, e0, e1] at h
  let D : TangentSpace I (c 0) →L[ℝ]
      TangentSpace I (riemannianExp I M (c 0) (T • curveVelocityWithin I c U 0)) :=
    mfderiv 𝓘(ℝ, TangentSpace I (c 0)) I (riemannianExp I M (c 0))
      (T • curveVelocityWithin I c U 0)
  change T ^ 2 * inner ℝ (D w) (D z) = _
  change _ = inner ℝ (D (T • w)) (D (T • z)) at h
  rw [D.map_smul, D.map_smul, real_inner_smul_left, real_inner_smul_right] at h
  linear_combination -h

/-- **Step 2**: `⟨d(exp_p)_{tu}(a), d(exp_p)_{tu}(b)⟩ = αβ + (s_κ(t)²/t²) ⟨w, z⟩` for `a = αu + w`,
`b = βu + z` with `w, z ⟂ u`; here `α = ⟨u, a⟩` and `⟨w, z⟩ = ⟨a, b⟩ - αβ`. -/
theorem metric_chart {κ : ℝ} (hκ : ConstantCurvature I M κ) {p : M} {u : TangentSpace I p}
    (hu : ‖u‖ = 1) {T : ℝ} (hT : 0 < T) (hdom : T • u ∈ expDomain I M p) (a b : TangentSpace I p) :
    (inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (T • u) a)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (T • u) b) : ℝ) =
      inner ℝ u a * inner ℝ u b +
        sn κ T ^ 2 / T ^ 2 * (inner ℝ a b - inner ℝ u a * inner ℝ u b) := by
  obtain ⟨c, U, hU, hUc, hc, hTU⟩ : ∃ (c : ℝ → M) (U : Set ℝ), IsOpen U ∧ IsPreconnected U ∧
      IsGeodesicCurveOnFrom I c U p u ∧ T ∈ U :=
    ⟨_, _, isOpen_geodesicInterval, isPreconnected_geodesicInterval,
      Exponential.maximal_isGeodesic p u, ((Exponential.geodesic_eq_exp p u T).1).2 hdom⟩
  have hgauss : ∀ x : TangentSpace I p, (inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (T • u) u)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (T • u) x) : ℝ) = inner ℝ u x := by
    intro x
    have h := Geodesics.gauss hdom x
    let D : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p (T • u)) :=
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (T • u)
    change (inner ℝ (D (T • u)) (D x) : ℝ) = _ at h
    rw [D.map_smul, real_inner_smul_left, real_inner_smul_left] at h
    exact mul_left_cancel₀ hT.ne' h
  obtain ⟨hg, h0, hi⟩ := hc
  obtain rfl : c 0 = p := congrArg TotalSpace.proj hi
  obtain rfl : curveVelocityWithin I c U 0 = u := Jacobi.mk_inj hi
  set u := curveVelocityWithin I c U 0 with hudef
  have huu : (inner ℝ u u : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h := metric_normal hκ hU hUc h0 hg hu hT hTU
    (w := a - (inner ℝ u a : ℝ) • u) (z := b - (inner ℝ u b : ℝ) • u)
    (by rw [inner_sub_left, real_inner_smul_left, huu, mul_one, real_inner_comm, sub_self])
    (by rw [inner_sub_left, real_inner_smul_left, huu, mul_one, real_inner_comm, sub_self])
  let D : TangentSpace I (c 0) →L[ℝ] TangentSpace I (riemannianExp I M (c 0) (T • u)) :=
    mfderiv 𝓘(ℝ, TangentSpace I (c 0)) I (riemannianExp I M (c 0)) (T • u)
  change ∀ x, (inner ℝ (D u) (D x) : ℝ) = inner ℝ u x at hgauss
  change T ^ 2 * inner ℝ (D (a - (inner ℝ u a : ℝ) • u)) (D (b - (inner ℝ u b : ℝ) • u)) = _ at h
  change (inner ℝ (D a) (D b) : ℝ) = _
  have hgauss' : ∀ x, (inner ℝ (D x) (D u) : ℝ) = inner ℝ u x := fun x ↦ by
    rw [real_inner_comm, hgauss]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hgauss, hgauss', huu, real_inner_comm u a] at h
  field_simp
  linear_combination h

/-! ### Step 3: the isometry -/

section isometry

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [T2Space M'] [IsManifold I' ∞ M']
  [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' ↦ TangentSpace I' x)]

theorem dexp_zero (p : M) (a : TangentSpace I p) :
    TotalSpace.mk' E (riemannianExp I M p 0)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 a) = TotalSpace.mk' E p a :=
  TotalSpace.ext_iff.mpr ⟨riemannianExp_zero p, heq_of_eq (Exponential.exp_deriv_zero p a)⟩

/-- The images of `a, b` and of `Aa, Ab` under the derivatives of the exponential maps have the same
inner product. -/
theorem compare {κ : ℝ} (hκ : ConstantCurvature I M κ) (hκ' : ConstantCurvature I' M' κ)
    {p : M} {p' : M'} (A : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace I' p') {y : TangentSpace I p}
    (hy : y ∈ expDomain I M p) (hy' : A y ∈ expDomain I' M' p') (a b : TangentSpace I p) :
    (inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I' p') I' (riemannianExp I' M' p') (A y) (A a))
      (mfderiv 𝓘(ℝ, TangentSpace I' p') I' (riemannianExp I' M' p') (A y) (A b)) : ℝ) =
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) y a)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) y b) := by
  rcases eq_or_ne y 0 with rfl | hne
  · rw [A.map_zero, inner_of_mk (dexp_zero p' (A a)) (dexp_zero p' (A b)),
      inner_of_mk (dexp_zero p a) (dexp_zero p b), A.inner_map_map]
  have hT : 0 < ‖y‖ := norm_pos_iff.2 hne
  obtain ⟨u, hu, hyu⟩ : ∃ u : TangentSpace I p, ‖u‖ = 1 ∧ y = ‖y‖ • u :=
    ⟨‖y‖⁻¹ • y, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hT.ne'],
      by rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul]⟩
  generalize ‖y‖ = T at hT hyu
  subst hyu
  have hAu : A (T • u) = T • A u := A.map_smul T u
  rw [hAu] at hy' ⊢
  rw [metric_chart hκ hu hT hy a b, metric_chart hκ' (by rw [A.norm_map, hu]) hT hy' (A a) (A b)]
  simp only [A.inner_map_map]

variable (I M I' M') in
/-- The map `F = exp_{p'} ∘ A ∘ exp_p⁻¹` on `U = exp_p(ball 0 ε)`. -/
def isom (p : M) (p' : M') (A : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace I' p') (ε : ℝ) (x : M) : M' :=
  riemannianExp I' M' p' (A (riemannianLog I M p (Metric.ball 0 ε) x))

variable (I I') in
/-- `F` is an isometry of the open set `U` onto the open set `U'`: a diffeomorphism whose derivatives
preserve the inner products. -/
structure IsIsometry (F : M → M') (U : Set M) (U' : Set M') : Prop where
  isOpen_source : IsOpen U
  isOpen_target : IsOpen U'
  bijOn : BijOn F U U'
  smooth : ContMDiffOn I I' ∞ F U
  smooth_inv : ∃ G : M' → M, LeftInvOn G F U ∧ ContMDiffOn I' I ∞ G U'
  inner_eq : ∀ x ∈ U, ∀ ξ η : TangentSpace I x,
    (inner ℝ (mfderiv I I' F x ξ) (mfderiv I I' F x η) : ℝ) = inner ℝ ξ η

variable {p : M} {p' : M'} {A : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace I' p'} {ε : ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ E']
  [I'.Boundaryless] [T2Space M'] [IsManifold I' ∞ M']
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' ↦ TangentSpace I' x)] in
theorem A_ball {y : TangentSpace I p} (hy : y ∈ Metric.ball 0 ε) :
    A y ∈ Metric.ball (0 : TangentSpace I' p') ε := by
  rw [mem_ball_zero_iff] at hy ⊢
  rwa [A.norm_map]

omit [I.Boundaryless] [T2Space M] [I'.Boundaryless] [T2Space M'] in
theorem isom_exp (h : IsNormalDomain I M p (Metric.ball 0 ε)) {y : TangentSpace I p}
    (hy : y ∈ Metric.ball 0 ε) :
    isom I M I' M' p p' A ε (riemannianExp I M p y) = riemannianExp I' M' p' (A y) := by
  rw [isom, h.riemannianLog_riemannianExp hy]

omit [I.Boundaryless] [T2Space M] [I'.Boundaryless] [T2Space M'] in
theorem isom_mapsTo : MapsTo (isom I M I' M' p p' A ε) (riemannianExp I M p '' Metric.ball 0 ε)
    (riemannianExp I' M' p' '' Metric.ball 0 ε) := fun _ hx ↦
  ⟨_, A_ball (riemannianLog_mem hx), rfl⟩

omit [I.Boundaryless] [T2Space M] [I'.Boundaryless] [T2Space M'] in
theorem isom_leftInv (h' : IsNormalDomain I' M' p' (Metric.ball 0 ε)) :
    LeftInvOn (isom I' M' I M p' p A.symm ε) (isom I M I' M' p p' A ε)
      (riemannianExp I M p '' Metric.ball 0 ε) := fun x hx ↦ by
  rw [isom, isom, h'.riemannianLog_riemannianExp (A_ball (riemannianLog_mem hx)),
    A.symm_apply_apply, riemannianExp_riemannianLog hx]

omit [I.Boundaryless] [T2Space M] in
theorem isom_smooth (h : IsNormalDomain I M p (Metric.ball 0 ε))
    (h' : IsNormalDomain I' M' p' (Metric.ball 0 ε)) :
    ContMDiffOn I I' ∞ (isom I M I' M' p p' A ε) (riemannianExp I M p '' Metric.ball 0 ε) := by
  intro x hx
  have h1 := Exponential.exp_fibre_smooth
    (h'.subset_expDomain (A_ball (A := A) (riemannianLog_mem hx)))
  have h2 : ContMDiff 𝓘(ℝ, TangentSpace I p) 𝓘(ℝ, TangentSpace I' p') ∞ A :=
    contMDiff_iff_contDiff.2 A.contDiff
  exact (h1.comp _ h2.contMDiffAt).comp_contMDiffWithinAt x (h.contMDiffOn_riemannianLog x hx)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M']
  [IsManifold I' ∞ M'] [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' ↦ TangentSpace I' x)] in
/-- The chain rule for `F ∘ e = g ∘ L` with a linear map `L`. -/
theorem chain {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] (L : V ≃ₗᵢ[ℝ] V') {e : V → M} {F : M → M'} {g : V' → M'} {y : V}
    (he : MDifferentiableAt 𝓘(ℝ, V) I e y) (hF : MDifferentiableAt I I' F (e y))
    (hg : MDifferentiableAt 𝓘(ℝ, V') I' g (L y)) (h0 : F (e y) = g (L y))
    (h : F ∘ e =ᶠ[𝓝 y] g ∘ L) (a : V) :
    TotalSpace.mk' E' (F (e y)) (mfderiv I I' F (e y) (mfderiv 𝓘(ℝ, V) I e y a)) =
      TotalSpace.mk' E' (g (L y)) (mfderiv 𝓘(ℝ, V') I' g (L y) (L a)) := by
  have hL : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V') L y (L.toContinuousLinearEquiv : V →L[ℝ] V') :=
    L.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
  have h1 := hF.hasMFDerivAt.comp y he.hasMFDerivAt
  have h2 := (hg.hasMFDerivAt.comp y hL).congr_of_eventuallyEq h
  exact TotalSpace.ext_iff.mpr ⟨h0, heq_of_eq (DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) a)⟩

/-- The derivative of `F` sends `d(exp_p)_y(a)` to `d(exp_{p'})_{Ay}(Aa)`. -/
theorem isom_deriv (h : IsNormalDomain I M p (Metric.ball 0 ε))
    (h' : IsNormalDomain I' M' p' (Metric.ball 0 ε)) {y : TangentSpace I p}
    (hy : y ∈ Metric.ball 0 ε) (a : TangentSpace I p) :
    TotalSpace.mk' E' (isom I M I' M' p p' A ε (riemannianExp I M p y))
      (mfderiv I I' (isom I M I' M' p p' A ε) (riemannianExp I M p y)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) y a)) =
    TotalSpace.mk' E' (riemannianExp I' M' p' (A y))
      (mfderiv 𝓘(ℝ, TangentSpace I' p') I' (riemannianExp I' M' p') (A y) (A a)) := by
  have hUo : IsOpen (riemannianExp I M p '' Metric.ball 0 ε) := by
    rw [← h.toPartialDiffeomorph_target]; exact h.toPartialDiffeomorph.open_target
  have hF := (((isom_smooth (A := A) h h') _ (mem_image_of_mem _ hy)).contMDiffAt
    (hUo.mem_nhds (mem_image_of_mem _ hy))).mdifferentiableAt (by simp)
  have hexp := (Exponential.exp_fibre_smooth (h.subset_expDomain hy)).mdifferentiableAt (by simp)
  have hexp' := (Exponential.exp_fibre_smooth
    (h'.subset_expDomain (A_ball (A := A) hy))).mdifferentiableAt (by simp)
  exact chain A hexp hF hexp' (isom_exp h hy)
    (mem_of_superset (h.isOpen.mem_nhds hy) fun z hz ↦ isom_exp (A := A) h hz) a

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [FiniteDimensional ℝ E'] [I'.Boundaryless]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [T2Space M']
  [IsManifold I' ∞ M'] [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' ↦ TangentSpace I' x)] in
theorem mk_mfderiv (F : M → M') {x y : M} {ξ : TangentSpace I x} {η : TangentSpace I y}
    (h : TotalSpace.mk' E x ξ = TotalSpace.mk' E y η) :
    TotalSpace.mk' E' (F x) (mfderiv I I' F x ξ) = TotalSpace.mk' E' (F y) (mfderiv I I' F y η) := by
  obtain rfl : x = y := congrArg TotalSpace.proj h
  rw [Jacobi.mk_inj h]

/-- **Step 3**: `F` is an isometry with `F(p) = p'` and `dF_p = A`. -/
theorem isometry {κ : ℝ} (hκ : ConstantCurvature I M κ) (hκ' : ConstantCurvature I' M' κ)
    (h : IsNormalDomain I M p (Metric.ball 0 ε)) (h' : IsNormalDomain I' M' p' (Metric.ball 0 ε)) :
    IsIsometry I I' (isom I M I' M' p p' A ε) (riemannianExp I M p '' Metric.ball 0 ε)
      (riemannianExp I' M' p' '' Metric.ball 0 ε) ∧
    isom I M I' M' p p' A ε p = p' ∧
    ∀ w : TangentSpace I p, TotalSpace.mk' E' (isom I M I' M' p p' A ε p)
      (mfderiv I I' (isom I M I' M' p p' A ε) p w) = TotalSpace.mk' E' p' (A w) := by
  have hp : isom I M I' M' p p' A ε p = p' := by
    rw [isom, h.riemannianLog_self, A.map_zero, riemannianExp_zero]
  refine ⟨⟨?_, ?_, ?_, isom_smooth h h',
    ⟨isom I' M' I M p' p A.symm ε, isom_leftInv h', isom_smooth h' h⟩, ?_⟩, hp, fun w ↦ ?_⟩
  · rw [← h.toPartialDiffeomorph_target]; exact h.toPartialDiffeomorph.open_target
  · rw [← h'.toPartialDiffeomorph_target]; exact h'.toPartialDiffeomorph.open_target
  · have hr := isom_leftInv (A := A.symm) h
    rw [A.symm_symm] at hr
    exact ⟨isom_mapsTo, (isom_leftInv h').injOn, hr.surjOn isom_mapsTo⟩
  · rintro _ ⟨y, hy, rfl⟩ ξ η
    have hsurj : ∀ ξ : TangentSpace I (riemannianExp I M p y), ∃ a : TangentSpace I p,
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) y a = ξ := fun ξ ↦
      ⟨_, DFunLike.congr_fun (h.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hy) ξ⟩
    obtain ⟨a, rfl⟩ := hsurj ξ
    obtain ⟨b, rfl⟩ := hsurj η
    rw [inner_of_mk (isom_deriv h h' hy a) (isom_deriv h h' hy b)]
    exact compare hκ hκ' A (h.subset_expDomain hy) (h'.subset_expDomain (A_ball hy)) a b
  · exact (mk_mfderiv _ (dexp_zero p w)).symm.trans ((isom_deriv (A := A) h h' h.zero_mem w).trans
      (by rw [A.map_zero]; exact dexp_zero p' (A w)))

end isometry

/-! ### The flat case and the theorem -/

/-- A flat manifold is locally isometric to `ℝⁿ`, where `n` is its dimension. -/
theorem flat (h0 : ConstantCurvature I M 0) (p : M) :
    ∃ (F : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (U : Set M)
      (U' : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))), p ∈ U ∧
      IsIsometry I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) F U U' := by
  let R := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hR : ConstantCurvature 𝓘(ℝ, R) R 0 := fun x v w _ ↦ by
    rw [curvatureTensor_leviCivitaConnection_model_space]
    simp
  obtain ⟨W, -, hpW, ε, hε, hW, -⟩ := Exponential.uniform (I := I) p
  have h : IsNormalDomain I M p (Metric.ball 0 ε) :=
    ⟨Metric.isOpen_ball, Metric.mem_ball_self hε,
      (convex_ball _ _).starConvex (Metric.mem_ball_self hε), (hW p hpW).1, (hW p hpW).2.1,
      (hW p hpW).2.2.1⟩
  have : FiniteDimensional ℝ (TangentSpace I p) := inferInstanceAs (FiniteDimensional ℝ E)
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, R) (0 : R)) := inferInstanceAs (FiniteDimensional ℝ R)
  have hdim : Module.finrank ℝ (TangentSpace I p) = Module.finrank ℝ (TangentSpace 𝓘(ℝ, R) (0 : R)) :=
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := Module.finrank ℝ E)).symm
  let A : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, R) (0 : R) :=
    (stdOrthonormalBasis ℝ (TangentSpace I p)).equiv
      (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, R) (0 : R))) (finCongr hdim)
  exact ⟨_, _, _, (⟨0, Metric.mem_ball_self hε, riemannianExp_zero p⟩ :
      p ∈ riemannianExp I M p '' Metric.ball 0 ε),
    (isometry (A := A) h0 hR h (isNormalDomain_ball_model_space (0 : R) hε)).1⟩

/-- **geo.riemannian.constant.proof.** Let all sectional curvatures of `M` and `M'` be `κ`, let
`A : T_pM → T_{p'}M'` be a linear isometry onto, and let `exp_p` and `exp_{p'}` be diffeomorphisms on
the balls of radius `ε`. Then `F = exp_{p'} ∘ A ∘ exp_p⁻¹` is an isometry of `U = exp_p(ball)` onto
`U' = exp_{p'}(ball)` with `F(p) = p'` and `dF_p = A`. A manifold of curvature `0` is locally
isometric to `ℝⁿ`. -/
theorem main {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [T2Space M'] [IsManifold I' ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
    [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' ↦ TangentSpace I' x)] :
    (∀ κ : ℝ, ConstantCurvature I M κ → ConstantCurvature I' M' κ → ∀ (p : M) (p' : M')
      (A : TangentSpace I p ≃ₗᵢ[ℝ] TangentSpace I' p') (ε : ℝ), 0 < ε →
      IsNormalDomain I M p (Metric.ball 0 ε) → IsNormalDomain I' M' p' (Metric.ball 0 ε) →
      let F : M → M' := fun x ↦
        riemannianExp I' M' p' (A (riemannianLog I M p (Metric.ball 0 ε) x))
      IsIsometry I I' F (riemannianExp I M p '' Metric.ball 0 ε)
        (riemannianExp I' M' p' '' Metric.ball 0 ε) ∧
      F p = p' ∧
      ∀ w : TangentSpace I p,
        TotalSpace.mk' E' (F p) (mfderiv I I' F p w) = TotalSpace.mk' E' p' (A w)) ∧
    (ConstantCurvature I M 0 → ∀ p : M,
      ∃ (F : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (U : Set M)
        (U' : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))), p ∈ U ∧
        IsIsometry I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) F U U') :=
  ⟨fun _ hκ hκ' _ _ _ _ _ h h' ↦ isometry hκ hκ' h h', flat⟩

end Arche.Lessons.Riemannian.Constant


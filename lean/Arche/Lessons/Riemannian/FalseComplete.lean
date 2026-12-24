import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Opens
import TauCeti.Geometry.Manifold.Riemannian.Convex
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Geodesic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Geodesics can stop

In the open unit ball of ordinary space a straight line reaches the missing edge after a finite
time.
-/

open Set Bundle Manifold TauCeti.Manifold CovariantDerivative TopologicalSpace
open scoped Manifold ContDiff Topology TauCeti

noncomputable section

namespace Arche.Lessons.Riemannian.FalseComplete

variable {n : ℕ}

/-- Ordinary space. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

set_option linter.unusedSectionVars false

/-- The open unit ball `M`. It is an open submanifold of ordinary space and carries the ordinary
inner product on each tangent space. -/
def Ball (n : ℕ) : Opens (Space n) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

theorem mem_ball {x : Space n} : x ∈ Ball n ↔ ‖x‖ < 1 := by
  simp [Ball, ← SetLike.mem_coe]

/-- The functions `g_ij` are constant, so all `Γ_ij^k` are zero. -/
theorem christoffel_eq_zero (p : Ball n) :
    christoffelMap (Module.finBasis ℝ (Space n))
      ((leviCivitaConnection 𝓘(ℝ, Space n) (Ball n)).isCovariantDerivativeOn
        (s := (trivializationAt (Space n) (TangentSpace 𝓘(ℝ, Space n)) p).baseSet)) p = 0 := by
  rw [christoffelMap_opens_eq_christoffelSecondKind (U := Ball n)
    (G := fun _ => innerSL ℝ) (fun p w z => rfl)]
  ext v w
  simp [christoffelSecondKind]

/-- The equation of a geodesic in the ball is `c'' = 0` in the ordinary sense. -/
theorem geodesic_iff {γ : ℝ → Ball n} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    IsGeodesicCurveOn 𝓘(ℝ, Space n) γ s ↔
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space n) 2 γ s ∧
        ∀ t ∈ s, derivWithin (derivWithin (fun r => (γ r : Space n)) s) s t = 0 := by
  rw [isGeodesicCurveOn_iff_chart hs]
  refine and_congr_right fun _ => forall₂_congr fun t _ => ?_
  rw [christoffel_eq_zero]
  simp only [zero_apply, add_zero]
  exact Iff.rfl

/-- A curve in the ball is as smooth as the curve in space. -/
theorem contMDiffOn_coe {γ : ℝ → Ball n} {s : Set ℝ} {k : ℕ∞ω} :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Space n) k γ s ↔
      ContDiffOn ℝ k (fun r => (γ r : Space n)) s := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact (TauCeti.ContMDiffOn.subtypeVal_comp_iff (Ball n) γ s).symm

/-- On an interval the solutions of `f'' = 0` are the straight lines. -/
theorem line_of_deriv_two {f : ℝ → Space n} {J : Set ℝ} (hJ : J.OrdConnected)
    (hs : UniqueDiffOn ℝ J) (hd : ContDiffOn ℝ 2 f J)
    (h2 : ∀ t ∈ J, derivWithin (derivWithin f J) J t = 0) {t₀ t : ℝ} (h0 : t₀ ∈ J)
    (ht : t ∈ J) : f t = f t₀ + (t - t₀) • derivWithin f J t₀ := by
  -- a function whose derivative is zero is constant on the interval
  have const : ∀ g : ℝ → Space n, (∀ r ∈ J, HasDerivWithinAt g 0 J r) → ∀ r ∈ J, g r = g t₀ :=
    fun g hg r hr => hJ.convex.is_const_of_fderivWithin_eq_zero
      (fun x hx => (hg x hx).differentiableWithinAt)
      (fun x hx => by
        rw [(hg x hx).hasFDerivWithinAt.fderivWithin (hs x hx)]
        ext
        simp) hr h0
  have hf1 : DifferentiableOn ℝ (derivWithin f J) J :=
    (hd.derivWithin hs (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have hv := const (derivWithin f J) fun r hr => by
    simpa only [h2 r hr] using (hf1 r hr).hasDerivWithinAt
  set v := derivWithin f J t₀ with hvdef
  have := const (fun r => f r - (r - t₀) • v) (fun r hr => by
    have h₁ := (hd.differentiableOn two_ne_zero r hr).hasDerivWithinAt
    rw [hv r hr] at h₁
    have h₂ : HasDerivWithinAt (fun r : ℝ => (r - t₀) • v) v J r := by
      have := (((hasDerivAt_id r).sub_const t₀).smul_const v).hasDerivWithinAt (s := J)
      rwa [one_smul] at this
    have h₃ := h₁.sub h₂
    rw [sub_self] at h₃
    exact h₃) t ht
  simp only [sub_self, zero_smul, sub_zero] at this
  rw [← this, sub_add_cancel]

/-- A geodesic of the ball on an interval that contains `0` is a straight line. -/
theorem eq_line {γ : ℝ → Ball n} {J : Set ℝ} (hJ : J.OrdConnected)
    (hγ : IsGeodesicCurveOn 𝓘(ℝ, Space n) γ J) (h0 : (0 : ℝ) ∈ J) {t : ℝ} (ht : t ∈ J) :
    (γ t : Space n) = γ 0 + t • derivWithin (fun r => (γ r : Space n)) J 0 := by
  obtain ⟨hc, h2⟩ := (geodesic_iff hγ.uniqueDiffOn).mp hγ
  have := line_of_deriv_two hJ hγ.uniqueDiffOn (contMDiffOn_coe.mp hc) h2 h0 ht
  rwa [sub_zero] at this

/-! ### What is true -/

/-- The equation of a geodesic in ordinary space. -/
theorem geodesic_space_iff {γ : ℝ → Space n} {s : Set ℝ} (hs : UniqueDiffOn ℝ s) :
    IsGeodesicCurveOn 𝓘(ℝ, Space n) γ s ↔
      ContDiffOn ℝ 2 γ s ∧ ∀ t ∈ s, derivWithin (derivWithin γ s) s t = 0 := by
  rw [isGeodesicCurveOn_iff_chart hs, contMDiffOn_iff_contDiffOn]
  refine and_congr_right fun _ => forall₂_congr fun t _ => ?_
  rw [christoffelMap_leviCivita_model_space]
  simp only [zero_apply, add_zero]
  exact Iff.rfl

/-- If a Riemannian manifold is isometric to ordinary space, each geodesic on an interval extends
to a geodesic on `ℝ`: carry the straight line back. -/
theorem extends_of_isometry {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
    [IsManifold 𝓘(ℝ, Space n) 2 M]
    [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Space n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Space n) 1 (Space n)
      (fun x : M => TangentSpace 𝓘(ℝ, Space n) x)]
    (Φ : TauCeti.RiemannianIsometry 𝓘(ℝ, Space n) 𝓘(ℝ, Space n) M (Space n))
    {γ : ℝ → M} {J : Set ℝ} (hJ : J.OrdConnected) (hne : J.Nonempty)
    (hγ : IsGeodesicCurveOn 𝓘(ℝ, Space n) γ J) :
    ∃ γ' : ℝ → M, IsGeodesicCurve 𝓘(ℝ, Space n) γ' ∧ EqOn γ' γ J := by
  obtain ⟨t₀, h0⟩ := hne
  have hs := hγ.uniqueDiffOn
  obtain ⟨hc, h2⟩ := (geodesic_space_iff hs).mp (Φ.isGeodesicCurveOn_comp_iff.mpr hγ)
  set v := derivWithin (Φ ∘ γ) J t₀ with hv
  set l : ℝ → Space n := fun t => Φ (γ t₀) + (t - t₀) • v with hl
  have hl1 : deriv l = fun _ => v := by
    funext t
    have := (((hasDerivAt_id t).sub_const t₀).smul_const v).const_add (Φ (γ t₀))
    rw [one_smul] at this
    exact this.deriv
  refine ⟨Φ.symm ∘ l, ?_, fun t ht => ?_⟩
  · rw [← Φ.isGeodesicCurve_comp_iff, ← Function.comp_assoc, Φ.self_comp_symm,
      Function.id_comp, ← isGeodesicCurveOn_univ, geodesic_space_iff uniqueDiffOn_univ]
    refine ⟨by fun_prop, fun t _ => ?_⟩
    rw [derivWithin_univ, derivWithin_univ, hl1, deriv_const]
  · have := line_of_deriv_two hJ hs hc h2 h0 ht
    simp only [Function.comp_apply] at this ⊢
    rw [← hv] at this
    simp only [hl]
    rw [← this, Φ.symm_apply_apply]

/-- The diffeomorphism `x ↦ x / √(1 - |x|²)` from the ball onto the space. -/
def toSpace (n : ℕ) :
    Diffeomorph 𝓘(ℝ, Space n) 𝓘(ℝ, Space n) (Ball n) (Space n) ∞ where
  toFun x := OpenPartialHomeomorph.univUnitBall.symm (x : Space n)
  invFun y := ⟨OpenPartialHomeomorph.univUnitBall y,
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ y)⟩
  left_inv x := Subtype.ext (OpenPartialHomeomorph.univUnitBall.right_inv x.2)
  right_inv y := OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ y)
  contMDiff_toFun := ContDiffOn.contMDiff_comp_subtypeVal (U := Ball n)
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm
  contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff (Ball n) _).mp
    OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff

theorem toSpace_apply (x : Ball n) :
    toSpace n x = (√(1 - ‖(x : Space n)‖ ^ 2))⁻¹ • (x : Space n) := rfl

theorem toSpace_injective (x : Ball n) :
    Function.Injective (mfderiv 𝓘(ℝ, Space n) 𝓘(ℝ, Space n) (toSpace n) x) :=
  ((toSpace n).isInvertible_mfderiv (by simp) (x := x)).injective

/-- The inner products that `toSpace` carries over from the space to the ball. -/
abbrev carried (n : ℕ) : RiemannianBundle (fun x : Ball n => TangentSpace 𝓘(ℝ, Space n) x) :=
  TauCeti.immersionMetric (toSpace n) toSpace_injective

theorem carried_smooth (n : ℕ) : letI := carried n
    IsContMDiffRiemannianBundle 𝓘(ℝ, Space n) 1 (Space n)
      (fun x : Ball n => TangentSpace 𝓘(ℝ, Space n) x) :=
  TauCeti.isContMDiffRiemannianBundle_immersionMetric
    ((toSpace n).contMDiff.of_le (by norm_num)) toSpace_injective

/-- With the carried inner products every geodesic exists for all times. -/
theorem carried_extends {γ : ℝ → Ball n} {J : Set ℝ} (hJ : J.OrdConnected) (hne : J.Nonempty) :
    letI := carried n
    haveI := carried_smooth n
    IsGeodesicCurveOn 𝓘(ℝ, Space n) γ J →
      ∃ γ' : ℝ → Ball n, IsGeodesicCurve 𝓘(ℝ, Space n) γ' ∧ EqOn γ' γ J := by
  let _ := carried n
  have := carried_smooth n
  exact extends_of_isometry (toSpace n).immersionMetricRiemannianIsometry hJ hne

/-! ### The line that stops -/

variable [NeZero n]

/-- The first basis vector. -/
def e₁ : Space n := EuclideanSpace.single 0 1

theorem norm_e₁ : ‖(e₁ : Space n)‖ = 1 := by simp [e₁]

theorem smul_mem {t : ℝ} (ht : |t| < 1) : t • (e₁ : Space n) ∈ Ball n := by
  rw [mem_ball, norm_smul, norm_e₁, mul_one]
  exact ht

/-- The curve `t ↦ t e₁` in the ball, for `-1 < t < 1`. (At other times it has a value without a
meaning.) -/
def line (t : ℝ) : Ball n :=
  if h : |t| < 1 then ⟨t • e₁, smul_mem h⟩ else ⟨0, by simp [mem_ball]⟩

theorem line_coe {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : ((line t : Ball n) : Space n) = t • e₁ := by
  rw [line, dite_eq_left (abs_lt.mpr ht)]

theorem hasDerivAt_smul (t : ℝ) : HasDerivAt (fun r : ℝ => r • (e₁ : Space n)) e₁ t := by
  have := (hasDerivAt_id t).smul_const (e₁ : Space n)
  rwa [one_smul] at this

theorem line_geodesic : IsGeodesicCurveOn 𝓘(ℝ, Space n) (line (n := n)) (Ioo (-1) 1) := by
  have hs : UniqueDiffOn ℝ (Ioo (-1 : ℝ) 1) := isOpen_Ioo.uniqueDiffOn
  rw [geodesic_iff hs, contMDiffOn_coe]
  have h1 : EqOn (derivWithin (fun r => ((line r : Ball n) : Space n)) (Ioo (-1) 1)) (fun _ => e₁)
      (Ioo (-1) 1) := fun t ht => by
    rw [derivWithin_congr (f := fun r : ℝ => r • (e₁ : Space n)) (fun r hr => line_coe hr)
      (line_coe ht)]
    exact (hasDerivAt_smul t).hasDerivWithinAt.derivWithin (hs t ht)
  refine ⟨ContDiffOn.congr (f := fun r : ℝ => r • (e₁ : Space n)) (by fun_prop)
    fun r hr => line_coe hr, fun t ht => ?_⟩
  rw [derivWithin_congr h1 (h1 ht)]
  simp

/-- A geodesic with `c(0) = 0` and `c'(0) = e₁` on an interval is `t e₁`, and the interval lies in
`(-1, 1)`, because `e₁` and `-e₁` are not in the ball. -/
theorem largest_interval {γ : ℝ → Ball n} {J : Set ℝ} (hJ : J.OrdConnected)
    (hγ : IsGeodesicCurveOn 𝓘(ℝ, Space n) γ J) (h0 : (0 : ℝ) ∈ J)
    (hγ0 : (γ 0 : Space n) = 0) (hγ1 : derivWithin (fun r => (γ r : Space n)) J 0 = e₁) :
    J ⊆ Ioo (-1) 1 ∧ ∀ t ∈ J, γ t = line t := by
  have key : ∀ t ∈ J, (γ t : Space n) = t • e₁ := fun t ht => by
    rw [eq_line hJ hγ h0 ht, hγ0, hγ1, zero_add]
  have sub : J ⊆ Ioo (-1) 1 := fun t ht => by
    have h := mem_ball.mp (γ t).2
    rw [key t ht, norm_smul, norm_e₁, mul_one] at h
    exact abs_lt.mp h
  exact ⟨sub, fun t ht => Subtype.ext (by rw [key t ht, line_coe (sub ht)])⟩

/-- No geodesic on all of `ℝ` extends the line. -/
theorem no_extension : ¬ ∃ γ : ℝ → Ball n,
    IsGeodesicCurve 𝓘(ℝ, Space n) γ ∧ EqOn γ line (Ioo (-1) 1) := by
  rintro ⟨γ, hγ, he⟩
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have e0 : (γ 0 : Space n) = 0 := by rw [he h0, line_coe h0, zero_smul]
  have e1 : derivWithin (fun r => (γ r : Space n)) univ 0 = e₁ := by
    rw [derivWithin_univ]
    refine HasDerivAt.deriv ((hasDerivAt_smul 0).congr_of_eventuallyEq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    rw [he ht, line_coe ht]
  have := (largest_interval ordConnected_univ (isGeodesicCurveOn_univ.mpr hγ) (mem_univ 0)
    e0 e1).1 (mem_univ 1)
  exact lt_irrefl _ this.2

/-- The points `(1 - 1/(m+1)) e₁` form a Cauchy sequence. -/
def points (m : ℕ) : Ball n := line (1 - 1 / ((m : ℝ) + 1))

theorem points_coe (m : ℕ) : ((points m : Ball n) : Space n) = (1 - 1 / ((m : ℝ) + 1)) • e₁ := by
  have h : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have h' : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [m.cast_nonneg (α := ℝ)]
  exact line_coe ⟨by linarith, by linarith⟩

theorem tendsto_points : Filter.Tendsto (fun m => ((points m : Ball n) : Space n)) Filter.atTop
    (𝓝 e₁) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  have := this.smul_const (e₁ : Space n)
  simpa [points_coe] using this

theorem cauchy_points : CauchySeq (points : ℕ → Ball n) :=
  by
  have h := (tendsto_points (n := n)).cauchySeq
  exact isUniformEmbedding_subtypeVal.isUniformInducing.cauchy_map_iff.mp
    (by rw [Filter.map_map]; exact h)

theorem no_limit (x : Ball n) : ¬ Filter.Tendsto points Filter.atTop (𝓝 x) := fun h => by
  have h' : Filter.Tendsto (fun m => ((points m : Ball n) : Space n)) Filter.atTop (𝓝 x) :=
    (continuous_subtypeVal.tendsto x).comp h
  have := tendsto_nhds_unique h' tendsto_points
  have hx := mem_ball.mp x.2
  rw [this, norm_e₁] at hx
  exact lt_irrefl _ hx

theorem not_compact : ¬ CompactSpace (Ball n) := fun _ => by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchy_points (n := n))
  exact no_limit x hx

theorem bounded : Bornology.IsBounded (univ : Set (Ball n)) :=
  Metric.isBounded_iff.mpr ⟨2, fun x _ y _ => by
    have hx := mem_ball.mp x.2
    have hy := mem_ball.mp y.2
    calc dist x y = ‖(x : Space n) - y‖ := dist_eq_norm (x : Space n) y
      _ ≤ ‖(x : Space n)‖ + ‖(y : Space n)‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith⟩

theorem connected (n : ℕ) : ConnectedSpace (Ball n) :=
  isConnected_iff_connectedSpace.mp
    ((convex_ball (0 : Space n) 1).isConnected ⟨0, by simp⟩)

/-- Segments are the shortest curves and the ball is convex, so its distance is `|x - y|`. -/
theorem distance_eq (x y : Ball n) :
    riemannianEDist 𝓘(ℝ, Space n) x y = ENNReal.ofReal ‖(x : Space n) - y‖ := by
  rw [Opens.riemannianEDist_eq_enorm_sub_of_convex (Ball n) (convex_ball (0 : Space n) 1),
    ofReal_norm]

/-- Certifies `geo.riemannian.false-complete.witness`. The open unit ball of `ℝⁿ`, `n ≥ 1`, with
the ordinary inner products is a connected Riemannian manifold. The equation of its geodesics is
`c'' = 0`. The curve `t e₁` is a geodesic on `(-1, 1)`, which is the largest interval, and no
geodesic on `ℝ` extends it. The other conditions of Hopf and Rinow fail too. With the inner
products carried over from `ℝⁿ` by `x / √(1 - |x|²)` every geodesic exists for all times. -/
theorem false_complete (n : ℕ) [NeZero n] :
    ConnectedSpace (Ball n) ∧
    (∀ (γ : ℝ → Ball n) (s : Set ℝ), UniqueDiffOn ℝ s →
      (IsGeodesicCurveOn 𝓘(ℝ, Space n) γ s ↔
        ContDiffOn ℝ 2 (fun r => (γ r : Space n)) s ∧
          ∀ t ∈ s, derivWithin (derivWithin (fun r => (γ r : Space n)) s) s t = 0)) ∧
    (IsGeodesicCurveOn 𝓘(ℝ, Space n) (line (n := n)) (Ioo (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, ((line t : Ball n) : Space n) = t • e₁) ∧
    (∀ (γ : ℝ → Ball n) (J : Set ℝ), J.OrdConnected → IsGeodesicCurveOn 𝓘(ℝ, Space n) γ J →
      (0 : ℝ) ∈ J → (γ 0 : Space n) = 0 →
      derivWithin (fun r => (γ r : Space n)) J 0 = e₁ →
      J ⊆ Ioo (-1) 1 ∧ ∀ t ∈ J, γ t = line t) ∧
    (¬ ∃ γ : ℝ → Ball n, IsGeodesicCurve 𝓘(ℝ, Space n) γ ∧ EqOn γ line (Ioo (-1) 1)) ∧
    -- the other conditions
    ((∀ x y : Ball n,
        riemannianEDist 𝓘(ℝ, Space n) x y = ENNReal.ofReal ‖(x : Space n) - y‖) ∧
      (CauchySeq (points : ℕ → Ball n) ∧
        ∀ x : Ball n, ¬ Filter.Tendsto points Filter.atTop (𝓝 x)) ∧
      IsClosed (univ : Set (Ball n)) ∧ Bornology.IsBounded (univ : Set (Ball n)) ∧
      ¬ IsCompact (univ : Set (Ball n))) ∧
    -- the carried inner products
    ((∀ x : Ball n, toSpace n x = (√(1 - ‖(x : Space n)‖ ^ 2))⁻¹ • (x : Space n)) ∧
      ∀ (γ : ℝ → Ball n) (J : Set ℝ), J.OrdConnected → J.Nonempty →
        letI := carried n
        haveI := carried_smooth n
        IsGeodesicCurveOn 𝓘(ℝ, Space n) γ J →
          ∃ γ' : ℝ → Ball n, IsGeodesicCurve 𝓘(ℝ, Space n) γ' ∧ EqOn γ' γ J) := by
  refine ⟨connected n, fun γ s hs => ?_, ⟨line_geodesic, fun t ht => line_coe ht⟩,
    fun γ J hJ hγ h0 => largest_interval hJ hγ h0, no_extension,
    ⟨distance_eq, ⟨cauchy_points, no_limit⟩, isClosed_univ, bounded, ?_⟩, toSpace_apply,
    fun γ J hJ hne => carried_extends hJ hne⟩
  · rw [geodesic_iff hs, contMDiffOn_coe]
  · rw [isCompact_univ_iff]
    exact not_compact

end Arche.Lessons.Riemannian.FalseComplete

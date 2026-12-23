import Arche.Lessons.Riemannian.Synge
import Arche.Lessons.Coverings.FreeQuotient
import TauCeti.Algebra.GroupAction.DiagonalOrbits
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Manifold.Instances.RealProjectiveSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.Orientation.Prod
import TauCeti.Geometry.Manifold.Orientation.Quotient
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Topology.Covering.Proper

/-!
# No metric of positive curvature on the product of two projective planes

The quotient `N` of `S × S` by `β(x, y) = (-x, -y)` is compact, connected and orientable, has the
dimension `4` and a fundamental group of two elements, and it covers `P × P`. A metric of positive
curvature on `P × P` could be carried to `N`, against Synge's theorem.
-/

open Bundle CovariantDerivative Function Manifold Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Arche.Lessons.Riemannian.ProjectiveProduct

open Synge (PositiveCurvature)

/-! ### Synge's theorem on a covering -/

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]

omit [I.Boundaryless] in
/-- The sectional curvatures are the same at `x` and `ϖ(x)`. -/
theorem lift_positive [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)] {ϖ : X → M}
    (hϖ : IsLocalRiemannianIsometry I I ϖ) (hK : PositiveCurvature I M) :
    PositiveCurvature I X := fun x u v huv ↦ by
  have hinj : LinearIndependent ℝ ![mfderiv I I ϖ x u, mfderiv I I ϖ x v] := by
    have := huv.map' (mfderiv I I ϖ x).toLinearMap
      (LinearMap.ker_eq_bot.2 (hϖ.isInvertible_mfderiv x).injective)
    convert this using 1
    ext i
    fin_cases i <;> rfl
  have h := hK (ϖ x) _ _ hinj
  rwa [hϖ.inner_curvatureTensor_mfderiv, hϖ.inner_mfderiv, hϖ.norm_mfderiv, hϖ.norm_mfderiv] at h

/-- **Step 2**: a metric of positive curvature on `M` is carried to `X` by a local diffeomorphism
`X → M`, and if `X` is compact, connected and orientable and has an even dimension, then it is simply
connected by Synge's theorem. -/
theorem lift_synge [CompactSpace X] [ConnectedSpace X] {ϖ : X → M} (hϖ : IsLocalDiffeomorph I I ∞ ϖ)
    (hK : PositiveCurvature I M) (hn : Even (Module.finrank ℝ E)) (ho : Orientable I X) :
    SimplyConnectedSpace X := by
  let g := (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun y : M ↦ TangentSpace I y)).pullback ϖ (by simpa using hϖ.contMDiff)
    fun x ↦ ((hϖ x).isInvertible_mfderiv (by simp)).injective
  let : RiemannianBundle (fun x : X ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have hiso : IsLocalRiemannianIsometry I I ϖ :=
    { contMDiff := hϖ.contMDiff
      isInvertible_mfderiv := fun x ↦ (hϖ x).isInvertible_mfderiv (by simp)
      inner_mfderiv := fun x v w ↦ by
        change _ = g.inner x v w
        rw [ContMDiffRiemannianMetric.pullback_inner,
          ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
        rfl }
  have hKX : PositiveCurvature I X := lift_positive hiso hK
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) I
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : X ↦ TangentSpace I x)
  let : MetricSpace X := MetricSpace.ofRiemannianMetric I X
  exact (Synge.main hKX).1 hn ho

end Lift

/-! ### Step 1: the manifold in between -/

/-- The unit sphere of `ℝ³`. -/
abbrev S := sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1

/-- The real projective plane `S / {id, -id}`. -/
abbrev P := RealProjectiveSpace 2

instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) := ⟨by simp⟩

/-- The model of the products. -/
abbrev J := (𝓡 2).prod (𝓡 2)

instance : ContMDiffConstSMul J ∞ ℤˣ (S × S) where
  contMDiff_const_smul u := (contMDiff_const_smul u).prodMap (contMDiff_const_smul u)

instance : ContMDiffConstSMul J 1 ℤˣ (S × S) := inferInstance

/-- The quotient of `S × S` by `{id, β}` with `β(x, y) = (-x, -y)`, the sign `-1` acting as `β`. -/
abbrev N := MulAction.orbitRel.Quotient ℤˣ (S × S)

theorem beta (x : S × S) : (-1 : ℤˣ) • x = (-x.1, -x.2) :=
  Prod.ext (Sphere.neg_one_smul _) (Sphere.neg_one_smul _)

/-- The projection `S × S → N`. -/
def q : S × S → N := Quotient.mk (MulAction.orbitRel ℤˣ (S × S))

theorem q_covering : IsQuotientCoveringMap q ℤˣ :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := ℤˣ) (E := S × S)

/-- The natural map `N → P × P`. -/
def F : N → P × P := Quotient.lift (Prod.map (RealProjectiveSpace.mk 2) (RealProjectiveSpace.mk 2))
  fun x y hxy ↦ by
    obtain ⟨u, rfl⟩ := MulAction.orbitRel_apply.1 hxy
    obtain rfl | rfl := Int.units_eq_one_or u
    · simp
    · dsimp only
      rw [beta]
      simp only [Prod.map, RealProjectiveSpace.mk_neg]

theorem F_comp : F ∘ q = Prod.map (RealProjectiveSpace.mk 2) (RealProjectiveSpace.mk 2) := rfl

instance : ConnectedSpace S := by
  have := simplyConnectedSpace_sphere_euclideanSpace (le_refl 2)
  infer_instance

/-- `N → P × P` is a local diffeomorphism, since `S × S → N` and `S × S → P × P` are. -/
theorem F_local : IsLocalDiffeomorph J J ∞ F := fun y ↦ by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
  refine IsLocalDiffeomorphAt.of_comp_right (e := q) (I := J) (x := x) ?_
    (isLocalDiffeomorph_quotientMk (G := ℤˣ) (I := J) (n := ∞) x)
  rw [F_comp]
  exact IsLocalDiffeomorph.prodMap (RealProjectiveSpace.isLocalDiffeomorph_mk 2 ∞)
    (RealProjectiveSpace.isLocalDiffeomorph_mk 2 ∞) x

/-- `N` inherits an orientation: the antipode reverses the orientation of `S`, so `β` preserves the one
of `S × S`. -/
theorem N_orientable : Orientable J N := by
  let o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin (2 + 1))) (Fin (2 + 1)) :=
    (EuclideanSpace.basisFun (Fin (2 + 1)) ℝ).toBasis.orientation
  let o := o₀.sphereOrientation
  have hrev (x : S) := o₀.isOrientationReversingAt_neg_sphere even_two x
  have ho : ∀ (u : ℤˣ) (x : S × S),
      Orientation.IsOrientationPreservingAt (o.prod o) (o.prod o) (fun y : S × S ↦ u • y) x := fun u x ↦ by
    obtain rfl | rfl := Int.units_eq_one_or u
    · rw [show (fun y : S × S ↦ (1 : ℤˣ) • y) = id from funext (one_smul ℤˣ)]
      exact Orientation.isOrientationPreservingAt_id _ x
    · rw [show (fun y : S × S ↦ (-1 : ℤˣ) • y) = Prod.map (fun y ↦ -y) fun y ↦ -y from funext beta]
      exact (hrev x.1).prodMap (hrev x.2)
  exact ⟨⟨((o.prod o).quotient (G := ℤˣ) ho).reindex (finCongr (by simp))⟩⟩

/-- **Step 1**: `N` is a compact connected orientable manifold of dimension `4` with a fundamental group
of two elements, and the natural map `N → P × P` is a covering. -/
theorem between : CompactSpace N ∧ ConnectedSpace N ∧ Orientable J N ∧
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) = 4 ∧
    (∀ y : N, Nat.card (FundamentalGroup N y) = 2) ∧ IsCoveringMap F := by
  refine ⟨inferInstance, inferInstance, N_orientable, by simp, fun y ↦ ?_, ?_⟩
  · have := simplyConnectedSpace_sphere_euclideanSpace (le_refl 2)
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective y
    obtain ⟨φ, -⟩ := Coverings.FreeQuotient.endpointIso q_covering x
    have h := Nat.card_congr (MulOpposite.opEquiv.trans φ.toEquiv)
    refine h.trans ?_
    rw [Nat.card_eq_fintype_card]; rfl
  · exact F_local.isLocalHomeomorph.isCoveringMap_of_isProperMap F_local.contMDiff.continuous.isProperMap

/-- **No metric of positive curvature on `P × P`** (`x.geo.riemannian.projective-product.solution`):
there is no smooth Riemannian metric on the product of two real projective planes for which all
sectional curvatures are positive. -/
theorem main : ¬ ∃ g : ContMDiffRiemannianMetric J ∞ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
      (fun x : P × P ↦ TangentSpace J x),
    letI : RiemannianBundle (fun x : P × P ↦ TangentSpace J x) := ⟨g.toRiemannianMetric⟩
    ∀ (p : P × P) (u v : TangentSpace J p), LinearIndependent ℝ ![u, v] →
      0 < inner ℝ ((leviCivitaConnection J (P × P)).curvatureTensor p u v v) u /
        (‖u‖ ^ 2 * ‖v‖ ^ 2 - inner ℝ u v ^ 2) := by
  rintro ⟨g, hK⟩
  let : RiemannianBundle (fun x : P × P ↦ TangentSpace J x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hc, hconn, ho, hdim, hπ, -⟩ := between
  have : SimplyConnectedSpace N := lift_synge F_local hK (by rw [hdim]; decide) ho
  obtain ⟨y⟩ : Nonempty N := inferInstance
  have h := hπ y
  rw [Nat.card_of_subsingleton 1] at h
  exact absurd h (by decide)

end Arche.Lessons.Riemannian.ProjectiveProduct

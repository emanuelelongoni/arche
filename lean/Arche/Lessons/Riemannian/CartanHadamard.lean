import Arche.Lessons.Coverings.Criterion
import Arche.Lessons.Coverings.UniqueLift
import Arche.Lessons.Riemannian.LocalIsometry
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Covering.Clopen
import TauCeti.Topology.Covering.Homeomorph

/-!
# The theorem of Cartan and Hadamard

The certificate follows the three steps of the proof: a Jacobi field that starts at zero does not
return to zero, so `exp_p` is a local diffeomorphism; `T_pM` with the inner products carried over from
`M` is complete by the theorem of Hopf and Rinow, as its rays are geodesics; so `exp_p` is a covering,
and lifting gives the inverse map.
-/

open Bundle CovariantDerivative Filter Function Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Arche.Lessons.Riemannian.CartanHadamard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Curvature

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "∇" => leviCivitaConnection I M

variable (I M) in
/-- All sectional curvatures `R(x, y, y, x) / (|x|²|y|² - ⟨x, y⟩²)` are `≤ 0`. -/
def NonposCurvature : Prop :=
  ∀ (p : M) (x y : TangentSpace I p), LinearIndependent ℝ ![x, y] →
    inner ℝ ((∇).curvatureTensor p x y y) x / (‖x‖ ^ 2 * ‖y‖ ^ 2 - inner ℝ x y ^ 2) ≤ 0

/-! ### Step 1: Jacobi fields do not return -/

/-- `R(x, y, y, x)` is a sectional curvature multiplied by a square, or `0` if `x` and `y` are
linearly dependent. -/
theorem curvature_nonpos (hK : NonposCurvature I M) (p : M) (x y : TangentSpace I p) :
    (inner ℝ ((∇).curvatureTensor p x y y) x : ℝ) ≤ 0 := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  by_cases hli : LinearIndependent ℝ ![x, y]
  · have hpos : 0 < ‖x‖ ^ 2 * ‖y‖ ^ 2 - (inner ℝ x y : ℝ) ^ 2 := by
      have h1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 (hli.ne_zero 0)
      have h2 : (0 : ℝ) < ‖‖x‖ ^ 2 • y - (inner ℝ x y : ℝ) • x‖ ^ 2 := by
        refine pow_pos (norm_pos_iff.2 fun h ↦ ?_) 2
        have := (LinearIndependent.pair_iff.1 hli (-(inner ℝ x y : ℝ)) (‖x‖ ^ 2) (by
          rw [neg_smul, neg_add_eq_sub]; exact h)).2
        exact h1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right] at h2
      simp only [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm x y, RCLike.conj_to_real] at h2
      have h3 : (0 : ℝ) < ‖x‖ ^ 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - (inner ℝ x y : ℝ) ^ 2) := by
        nlinarith [h2]
      exact (mul_pos_iff_of_pos_left (pow_pos (norm_pos_iff.2 (hli.ne_zero 0)) 2)).1 h3
    have h := hK p x y hli
    rw [div_nonpos_iff] at h
    rcases h with h | h
    · exact absurd h.2 (not_le.2 hpos)
    · exact h.1
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    obtain ⟨a, rfl⟩ : ∃ a : ℝ, a • x = y := by
      by_contra! h
      exact hli ((LinearIndependent.pair_iff' hx).2 h)
    have := hm.inner_curvatureTensor_self_eq_zero (x := p) x (a • x) x
    simp [curvatureTensor_self] 

/-- For `φ = |J|²` we have `φ' = 2⟨J, J'⟩` and `φ'' = 2|J'|² - 2R(J, c', c', J) ≥ 0`. So if
`J(0) = 0` and `J'(0) ≠ 0`, then `J(1) ≠ 0`. -/
theorem no_return (hK : NonposCurvature I M) {c : ℝ → M} {J : ∀ t, TangentSpace I (c t)}
    (hJ : IsJacobiFieldOn I c J univ) (h0 : J 0 = 0) (h1 : alongCurveWithin (∇) c J univ 0 ≠ 0) :
    J 1 ≠ 0 := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  let J' := alongCurveWithin (∇) c J univ
  let ψ : ℝ → ℝ := fun t ↦ inner ℝ (J' t) (J t)
  have hφ (t : ℝ) : HasDerivAt (fun t ↦ (inner ℝ (J t) (J t) : ℝ)) (2 * ψ t) t := by
    have hd := hJ.differentiableWithinAt_sectionCoord (mem_univ t)
    have h := hm.hasDerivWithinAt_inner_alongCurveWithin
      (hJ.isGeodesicCurveOn.mdifferentiableOn t (mem_univ t)) hd hd
    refine hasDerivWithinAt_univ.1 (h.congr_deriv ?_)
    rw [real_inner_comm (J' t) (J t)]; ring
  have hψ (t : ℝ) : HasDerivAt ψ (‖J' t‖ ^ 2 -
      inner ℝ ((∇).curvatureTensor (c t) (J t) (curveVelocityWithin I c univ t)
        (curveVelocityWithin I c univ t)) (J t)) t := by
    have h := hJ.hasDerivWithinAt_inner_alongCurveWithin (W := J) (mem_univ t)
      ((hJ.contMDiffOn t (mem_univ t)).mdifferentiableWithinAt (by simp))
    rw [real_inner_self_eq_norm_sq] at h
    exact hasDerivWithinAt_univ.1 h
  have hψm : Monotone ψ := monotone_of_deriv_nonneg (fun t ↦ (hψ t).differentiableAt) fun t ↦ by
    rw [(hψ t).deriv]
    linarith [curvature_nonpos hK (c t) (J t) (curveVelocityWithin I c univ t),
      sq_nonneg ‖J' t‖]
  have hψ0 : ψ 0 = 0 := by simp only [ψ, h0, inner_zero_right]
  have hφm : MonotoneOn (fun t ↦ (inner ℝ (J t) (J t) : ℝ)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hφ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hφ t).deriv]
    linarith [hψm (le_of_lt (mem_Ioi.1 ht))]
  intro hJ1
  -- otherwise `φ = 0` on `[0, 1]`, but `φ''(0) > 0`
  have hzero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : J t = 0 := by
    have h := hφm (mem_Ici.2 ht.1) (mem_Ici.2 zero_le_one) ht.2
    simp only [hJ1, inner_zero_right] at h
    exact inner_self_eq_zero.1 (le_antisymm h real_inner_self_nonneg)
  have h2 : HasDerivWithinAt ψ 0 (Icc 0 1) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) (0 : ℝ)).congr (fun t ht ↦ by
      simp only [ψ, hzero t ht, inner_zero_right]) hψ0
  have h3 := (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)).eq_deriv _
    (hψ 0).hasDerivWithinAt h2
  rw [h0] at h3
  simp only [map_zero, LinearMap.zero_apply, inner_zero_left, sub_zero] at h3
  exact h1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))

variable [I.Boundaryless]

/-- The case of a geodesic `c` on `ℝ`, with `p = c(0)` and `v = c'(0)`. -/
theorem dexp_invertible_aux (hK : NonposCurvature I M) {c : ℝ → M}
    (hc : IsGeodesicCurveOn I c univ) :
    (mfderiv 𝓘(ℝ, TangentSpace I (c 0)) I (riemannianExp I M (c 0))
      (curveVelocityWithin I c univ 0)).IsInvertible := by
  have h := Jacobi.conjugate isPreconnected_univ (mem_univ (0 : ℝ)) hc (mem_univ (1 : ℝ)) one_ne_zero
  rw [one_smul] at h
  by_contra hinv
  obtain ⟨J, hJ, ⟨r, -, hr⟩, h0, h1⟩ := h.1 hinv
  refine no_return hK hJ h0 (fun h2 ↦ hr ?_) h1
  exact Jacobi.unique isPreconnected_univ hc (mem_univ (0 : ℝ)) hJ (isJacobiFieldOn_zero hc) h0
    (by rw [h2, alongCurveWithin_zero]) (mem_univ r)

omit [T2Space M] [I.Boundaryless] in
theorem dexp_move {p q : M} {u : TangentSpace I p} {v : TangentSpace I q}
    (h : TotalSpace.mk' E p u = TotalSpace.mk' E q v)
    (hu : (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u).IsInvertible) :
    (mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) v).IsInvertible := by
  obtain rfl : p = q := congrArg TotalSpace.proj h
  obtain rfl := Jacobi.mk_inj h
  exact hu

/-- **Step 1**: the derivative of `exp_p` is invertible at each `v ∈ T_pM`. -/
theorem dexp_invertible (hK : NonposCurvature I M) {p : M} (hp : expDomain I M p = univ)
    (v : TangentSpace I p) :
    (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v).IsInvertible := by
  have hJ : geodesicInterval I M p v = univ :=
    eq_univ_of_forall fun t ↦ (Exponential.geodesic_eq_exp p v t).1.2 (hp ▸ mem_univ _)
  have hfrom := Exponential.maximal_isGeodesic (I := I) p v
  rw [hJ] at hfrom
  exact dexp_move hfrom.initial_eq (dexp_invertible_aux hK hfrom.isGeodesicCurveOn)

/-- `exp_p` is a local diffeomorphism. -/
theorem exp_local (hK : NonposCurvature I M) {p : M} (hp : expDomain I M p = univ) :
    IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := fun v ↦
  isLocalDiffeomorphAt_of_injective_mfderiv (s := univ)
    (fun w _ ↦ (Exponential.exp_fibre_smooth (hp ▸ mem_univ w)).contMDiffWithinAt) isOpen_univ
    (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp) (dexp_invertible hK hp v).injective rfl

end Curvature

/-! ### Step 2: a complete metric on the tangent space -/

section Complete

variable [I.Boundaryless]

/-- By the theorem of Hopf and Rinow it is enough that `exp` is defined on one tangent space. -/
theorem all_of_one {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [T3Space X]
    [PreconnectedSpace X] [IsManifold I ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)] {x₀ : X}
    (h : expDomain I X x₀ = univ) (x : X) : expDomain I X x = univ := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : X ↦ TangentSpace I x)
  let : MetricSpace X := MetricSpace.ofRiemannianMetric I X
  have : Nonempty X := ⟨x₀⟩
  have h32 := (HopfRinow.main (I := I) (M := X)).1.out 3 2
  exact HopfRinow.exp_of_extend (h32.1 ⟨x₀, h⟩) x

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {p : M}

/-- **Step 2**: the inner products of `M`, carried to `T_pM` with the derivative of `exp_p`. -/
def metric (hl : IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)) :
    ContMDiffRiemannianMetric 𝓘(ℝ, TangentSpace I p) ∞ (TangentSpace I p)
      (fun v : TangentSpace I p ↦ TangentSpace 𝓘(ℝ, TangentSpace I p) v) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun y : M ↦ TangentSpace I y)).pullback (riemannianExp I M p)
    (by simpa using hl.contMDiff) fun v ↦ ((hl v).isInvertible_mfderiv (by simp)).injective

omit [I.Boundaryless] [T2Space M] in
theorem metric_inner (hl : IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p))
    (v : TangentSpace I p) (a b : TangentSpace 𝓘(ℝ, TangentSpace I p) v) :
    (metric hl).inner v a b =
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v a)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v b) := by
  rw [metric, ContMDiffRiemannianMetric.pullback_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

omit [I.Boundaryless] [T2Space M] in
/-- `exp_p` is a local isometry for this metric. -/
theorem exp_isometry (hl : IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p)) :
    IsLocalRiemannianIsometry 𝓘(ℝ, TangentSpace I p) I
      (riemannianExp I M p ∘ (WithMetric.ofWithMetric : WithMetric (metric hl) → TangentSpace I p)) where
  contMDiff := hl.contMDiff.comp WithMetric.contMDiff_ofWithMetric
  isInvertible_mfderiv := fun x ↦ by
    rw [WithMetric.mfderiv_comp_ofWithMetric]
    refine ((hl _).isInvertible_mfderiv (by simp)).comp ?_
    rw [WithMetric.mfderiv_ofWithMetric, ← ContinuousLinearEquiv.coe_refl]
    exact ContinuousLinearMap.isInvertible_equiv
  inner_mfderiv := fun x v w ↦ by
    simp only [WithMetric.inner_def, WithMetric.mfderiv_comp_ofWithMetric,
      ContinuousLinearMap.comp_apply, metric_inner]

omit [I.Boundaryless] [T2Space M] in
theorem mem_move {q r : M} {u : TangentSpace I q} {v : TangentSpace I r}
    (h : TotalSpace.mk' E q u = TotalSpace.mk' E r v) (hu : u ∈ expDomain I M q) :
    v ∈ expDomain I M r := by
  obtain rfl : q = r := congrArg TotalSpace.proj h
  obtain rfl := Jacobi.mk_inj h
  exact hu

/-- The curves `t ↦ tv` are sent to geodesics of `M`, so they are geodesics of `T_pM`. They begin at `0`
with the velocity `v` and exist for all times. So `T_pM` is complete at `0`, and everywhere. -/
theorem complete (hp : expDomain I M p = univ)
    (hl : IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p))
    (x : WithMetric (metric hl)) :
    expDomain 𝓘(ℝ, TangentSpace I p) (WithMetric (metric hl)) x = univ := by
  refine all_of_one (x₀ := WithMetric.toWithMetric (metric hl) 0) (eq_univ_of_forall fun v ↦ ?_) x
  let v' : TangentSpace I p := v
  let γ : ℝ → WithMetric (metric hl) := fun t ↦ WithMetric.toWithMetric _ (t • v')
  have hγs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I p) 2 γ :=
    WithMetric.contMDiff_toWithMetric.comp
      (contMDiff_iff_contDiff.2 (contDiff_id.smul contDiff_const))
  have hJ : geodesicInterval I M p v' = univ :=
    eq_univ_of_forall fun t ↦ (Exponential.geodesic_eq_exp p v' t).1.2 (hp ▸ mem_univ _)
  have hγ : IsGeodesicCurveOn 𝓘(ℝ, TangentSpace I p) γ univ := by
    rw [← (exp_isometry hl).isGeodesicCurveOn_comp_iff hγs.contMDiffOn]
    exact hJ ▸ (isGeodesicCurveOnFrom_riemannianExp_smul p v').isGeodesicCurveOn
  have hvel : curveVelocityWithin 𝓘(ℝ, TangentSpace I p) γ univ 0 = v := by
    rw [curveVelocityWithin_univ]
    have hd : HasDerivAt (fun t : ℝ ↦ t • v') v' 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v'
    have h := MDifferentiableAt.curveVelocity_comp_mfderiv
      (f := WithMetric.toWithMetric (metric hl)) (g := fun t : ℝ ↦ t • v') (t := 0)
      (WithMetric.contMDiff_toWithMetric (k := 1) _ |>.mdifferentiableAt one_ne_zero) hd
    exact h.trans (WithMetric.mfderiv_toWithMetric_apply _ _)
  have h := (Jacobi.geodesic_exp isPreconnected_univ (mem_univ (0 : ℝ)) hγ (mem_univ (1 : ℝ))).1
  have h0 : γ 0 = WithMetric.toWithMetric (metric hl) 0 := congrArg _ (zero_smul ℝ v')
  have hmk : TotalSpace.mk' (TangentSpace I p) (γ 0)
        (curveVelocityWithin 𝓘(ℝ, TangentSpace I p) γ univ 0) =
      TotalSpace.mk' (TangentSpace I p) (WithMetric.toWithMetric (metric hl) 0) v :=
    TotalSpace.ext_iff.mpr ⟨h0, heq_of_eq hvel⟩
  exact mem_move hmk h

end Complete

/-! ### Step 3: the conclusion -/

section Lift

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {e : V → M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
  [LocallyPathConnectedSpace X] [SimplyConnectedSpace X] {ϖ : X → M}

omit [FiniteDimensional ℝ E] in
/-- **Step 3**: let `e : V → M` be a covering by a vector space and `ϖ : X → M` one by a simply connected
space. The lift `h : X → V` of `ϖ` and the lift of `e` to `X` are inverse to each other, by the
uniqueness of lifts, and they are smooth. For `X = M` and `ϖ = id` this says that `e` is a
diffeomorphism. -/
theorem lifts (he : IsCoveringMap e) (hel : IsLocalDiffeomorph 𝓘(ℝ, V) I ∞ e)
    (hϖ : IsCoveringMap ϖ) (hϖl : IsLocalDiffeomorph I' I ∞ ϖ) {x₀ : X} (h0 : e 0 = ϖ x₀) :
    ∃ Φ : V ≃ₘ^∞⟮𝓘(ℝ, V), I'⟯ X, ϖ ∘ Φ = e := by
  obtain ⟨h, ⟨hx₀, hh⟩, -⟩ := Coverings.Criterion.simple he (A := X)
    (f := ⟨ϖ, hϖ.continuous⟩) (a₀ := x₀) (e₀ := 0) h0
  obtain ⟨k, ⟨hk0, hk⟩, -⟩ := Coverings.Criterion.simple hϖ (A := V)
    (f := ⟨e, he.continuous⟩) (a₀ := 0) (e₀ := x₀) h0.symm
  have hh' : e ∘ h = ϖ := hh
  have hk' : ϖ ∘ k = e := hk
  have h1 : h ∘ k = id := Coverings.UniqueLift.uniqueLift he (h.continuous.comp k.continuous)
    continuous_id (by rw [← comp_assoc, hh', hk', comp_id]) 0 (by simp [hk0, hx₀])
  have h2 : k ∘ h = id := Coverings.UniqueLift.uniqueLift hϖ (k.continuous.comp h.continuous)
    continuous_id (by rw [← comp_assoc, hk', hh', comp_id]) x₀ (by simp [hk0, hx₀])
  exact ⟨{ toFun := k, invFun := h, left_inv := congrFun h1, right_inv := congrFun h2
           contMDiff_toFun := (hϖl.comp_contMDiff_iff k.continuous).1 (hk' ▸ hel.contMDiff)
           contMDiff_invFun := (hel.comp_contMDiff_iff h.continuous).1 (hh' ▸ hϖl.contMDiff) }, hk'⟩

end Lift

/-- **geo.riemannian.cartan-hadamard.proof.** Let `M` be a complete connected Riemannian manifold, not
empty, with sectional curvatures `≤ 0`, and `p ∈ M`. Then `exp_p` is defined on `T_pM` and is a
covering. If `M` is simply connected, `exp_p` is a diffeomorphism. The universal covering space of
`M`, that is, each simply connected `X` with a smooth covering `ϖ : X → M`, is diffeomorphic to
`T_pM` over `M` and so to `ℝⁿ`. -/
theorem main [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [ConnectedSpace M] [CompleteSpace M] (hK : NonposCurvature I M) (p : M) :
    (expDomain I M p = univ ∧ Surjective (riemannianExp I M p) ∧
      IsLocalDiffeomorph 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) ∧
      IsCoveringMap (riemannianExp I M p)) ∧
    (SimplyConnectedSpace M →
      ∃ Φ : TangentSpace I p ≃ₘ^∞⟮𝓘(ℝ, TangentSpace I p), I⟯ M, ⇑Φ = riemannianExp I M p) ∧
    SimplyConnectedSpace (TangentSpace I p) ∧
    ∀ {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
      {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
      {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [SimplyConnectedSpace X] {ϖ : X → M},
      IsCoveringMap ϖ → IsLocalDiffeomorph I' I ∞ ϖ →
      (∃ Φ : TangentSpace I p ≃ₘ^∞⟮𝓘(ℝ, TangentSpace I p), I'⟯ X, ϖ ∘ Φ = riemannianExp I M p) ∧
      Nonempty (X ≃ₘ^∞⟮I', 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))⟯
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
  have : Nonempty M := ⟨p⟩
  have h12 := (HopfRinow.main (I := I) (M := M)).1.out 1 2
  have hp : expDomain I M p = univ := HopfRinow.exp_of_extend (h12.1 ‹_›) p
  have hl := exp_local hK hp
  have hiso := exp_isometry hl
  have hcov := LocalIsometry.covering hiso (complete hp hl)
  have hsurj := LocalIsometry.surjective hiso (complete hp hl)
  have hcov' : IsCoveringMap (riemannianExp I M p) :=
    (IsCoveringMap.comp_homeomorph_iff (WithMetric.homeomorph (metric hl))).1 hcov
  have hsurj' : Surjective (riemannianExp I M p) := hsurj.of_comp
  refine ⟨⟨hp, hsurj', hl, hcov'⟩, fun _ ↦ ?_, inferInstance, ?_⟩
  · have : LocallyPathConnectedSpace M := ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace I M
    obtain ⟨Φ, hΦ⟩ := lifts hcov' hl (Homeomorph.isCoveringMap (Homeomorph.refl M))
      (Diffeomorph.refl I M ∞).isLocalDiffeomorph (x₀ := p) (riemannianExp_zero p)
    exact ⟨Φ, hΦ⟩
  · intro E' _ _ _ H' _ I' X _ _ _ ϖ hϖ hϖl
    have : LocallyPathConnectedSpace X := ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace I' X
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, ϖ x₀ = p := (IsCoveringMap.surjective hϖ) p
    obtain ⟨Φ, hΦ⟩ := lifts hcov' hl hϖ hϖl (x₀ := x₀) ((riemannianExp_zero p).trans hx₀.symm)
    refine ⟨⟨Φ, hΦ⟩, ⟨Φ.symm.trans ?_⟩⟩
    exact ((stdOrthonormalBasis ℝ (TangentSpace I p)).repr.toContinuousLinearEquiv).toDiffeomorph

end Arche.Lessons.Riemannian.CartanHadamard

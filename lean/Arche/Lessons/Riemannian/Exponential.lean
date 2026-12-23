import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
import TauCeti.Topology.VectorBundle.Radius
import Mathlib.Tactic

/-!
# Geodesics and the exponential map

The certificate follows the four steps of the proof. The definitions are those of TauCeti:
`IsGeodesicCurveOn I c J` says that `c` is `C²` on `J` and that its covariant acceleration for the
Levi-Civita connection is zero on `J`; `maximalGeodesic I M p v` is the projection of the maximal
integral curve of the vector field `(u, -Γ(u, u))` on the tangent bundle; `geodesicInterval I M p v`
is the union of all open intervals around `0` with a geodesic with the initial data `(p, v)`; and
`riemannianExp I M p v = maximalGeodesic I M p v 1`, with the domain `expDomain I M p`.
-/

open Bundle CovariantDerivative Filter Function Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Arche.Lessons.Riemannian.Exponential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### Step 1: the equation -/

/-- `(|c'|²)' = 2⟨c'', c'⟩ = 0`, so a geodesic on an interval has constant speed. -/
theorem speed_constant {c : ℝ → M} {J : Set ℝ} (hc : IsGeodesicCurveOn I c J)
    (hJ : J.OrdConnected) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    ‖curveVelocityWithin I c J a‖ = ‖curveVelocityWithin I c J b‖ := by
  have hderiv : ∀ t ∈ J, HasDerivWithinAt (fun r ↦
      inner ℝ (curveVelocityWithin I c J r) (curveVelocityWithin I c J r)) 0 J t := by
    intro t ht
    have hd := differentiableWithinAt_sectionCoord_curveVelocityWithin c hc.uniqueDiffOn
      hc.contMDiffOn ht (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (c t))
    have h := (isMetricCompatible_leviCivitaConnection (I := I)
      (M := M)).hasDerivWithinAt_inner_alongCurveWithin (hc.mdifferentiableOn t ht) hd hd
    refine h.congr_deriv ?_
    have h0 := hc.accelerationWithin_eq_zero t ht
    rw [accelerationWithin_def] at h0
    rw [h0, inner_zero_left, inner_zero_right, add_zero]
  have h := hJ.convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun t ht ↦ (hderiv t ht).differentiableWithinAt)
    (fun t ht ↦ by simpa using (hderiv t ht).hasFDerivWithinAt.fderivWithin (hc.uniqueDiffOn t ht))
    ha hb
  simp only [real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

variable [I.Boundaryless] [T2Space M]

/-- The first order system on the tangent bundle is smooth, so it has a maximal solution. Its
projection is a geodesic with the given initial data. -/
theorem maximal_isGeodesic (p : M) (v : TangentSpace I p) :
    IsGeodesicCurveOnFrom I (maximalGeodesic I M p v) (geodesicInterval I M p v) p v := by
  have hz : IsMIntegralCurveOn (maximalIntegralCurve (geodesicSpray I M) (TotalSpace.mk' E p v))
      (geodesicSpray I M) (geodesicInterval I M p v) := by
    rw [← maximalIntegralCurveInterval_geodesicSpray]
    exact isMIntegralCurveOn_maximalIntegralCurve (contMDiff_one_geodesicSpray (I := I) (M := M))
  exact hz.isGeodesicCurveOnFrom_proj isOpen_geodesicInterval.uniqueDiffOn
    zero_mem_geodesicInterval maximalIntegralCurve_zero

/-- Uniqueness: every geodesic on an open interval with the same initial data is a part of the
maximal one. -/
theorem maximal_unique {p : M} {v : TangentSpace I p} {c : ℝ → M} {J : Set ℝ} (hJo : IsOpen J)
    (hJ : J.OrdConnected) (hc : IsGeodesicCurveOnFrom I c J p v) :
    J ⊆ geodesicInterval I M p v ∧ EqOn c (maximalGeodesic I M p v) J := by
  have key : ∀ t ∈ J, t ∈ geodesicInterval I M p v ∧ c t = maximalGeodesic I M p v t := by
    intro t ht
    obtain ⟨a, b, hab, hsub⟩ : ∃ a b : ℝ, uIcc 0 t ⊆ Ioo a b ∧ Ioo a b ⊆ J := by
      have h : uIcc 0 t ⊆ J := hJ.uIcc_subset hc.zero_mem ht
      obtain ⟨a, b, h1, h2⟩ := hJo.exists_Ioo_subset_of_uIcc_subset h
      exact ⟨a, b, h1, h2⟩
    have h0 : (0 : ℝ) ∈ Ioo a b := hab left_mem_uIcc
    have ht' : t ∈ Ioo a b := hab right_mem_uIcc
    have hc' := hc.mono (uniqueDiffOn_Ioo a b) hsub h0
    have hlift := (isMIntegralCurveOn_curveVelocityLiftWithin_iff (uniqueDiffOn_Ioo a b)
      hc'.isGeodesicCurveOn.contMDiffOn).2 hc'.isGeodesicCurveOn
    have hinit : curveVelocityLiftWithin I c (Ioo a b) 0 = TotalSpace.mk' E p v := by
      rw [curveVelocityLiftWithin_apply]; exact hc'.initial_eq
    refine ⟨hc'.subset_geodesicInterval ht', ?_⟩
    have h := hlift.eqOn_maximalIntegralCurve (contMDiff_one_geodesicSpray (I := I) (M := M))
      h0 hinit ht'
    rw [maximalGeodesic_def, h, curveVelocityLiftWithin_proj]
  exact ⟨fun t ht ↦ (key t ht).1, fun t ht ↦ (key t ht).2⟩

/-- `t ↦ c_v (a t)` has the acceleration `a² c_v'' = 0` and the velocity `a v` at `0`; so it is a
part of `c_{a v}`. -/
theorem scale_aux {p : M} {v : TangentSpace I p} {a t : ℝ} (ht : a * t ∈ geodesicInterval I M p v) :
    t ∈ geodesicInterval I M p (a • v) ∧
      maximalGeodesic I M p v (a * t) = maximalGeodesic I M p (a • v) t := by
  let P : Set ℝ := (fun s : ℝ ↦ a * s) ⁻¹' geodesicInterval I M p v
  have hPo : IsOpen P := isOpen_geodesicInterval.preimage (continuous_const.mul continuous_id)
  have hP : P.OrdConnected := by
    refine ((ordConnected_geodesicInterval (I := I) (p := p) (v := v)).convex.is_linear_preimage
      (f := fun s : ℝ ↦ a * s) ?_).ordConnected
    exact ⟨fun x y ↦ mul_add a x y, fun k x ↦ by simp only [smul_eq_mul]; ring⟩
  have h := (maximal_isGeodesic p v).comp_mul_left a hPo.uniqueDiffOn (fun _ hs ↦ hs)
    (show (0 : ℝ) ∈ P by simp [P])
  obtain ⟨h1, h2⟩ := maximal_unique hPo hP h
  exact ⟨h1 ht, h2 ht⟩

theorem scale (p : M) (v : TangentSpace I p) (a t : ℝ) :
    (t ∈ geodesicInterval I M p (a • v) ↔ a * t ∈ geodesicInterval I M p v) ∧
      (a * t ∈ geodesicInterval I M p v →
        maximalGeodesic I M p (a • v) t = maximalGeodesic I M p v (a * t)) := by
  refine ⟨⟨fun ht ↦ ?_, fun ht ↦ (scale_aux ht).1⟩, fun ht ↦ (scale_aux ht).2.symm⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have h := (scale_aux (v := a • v) (a := a⁻¹) (t := a * t)
      (by rwa [inv_mul_cancel_left₀ ha])).1
    rwa [inv_smul_smul₀ ha] at h

/-! ### Step 2: the exponential map -/

/-- `𝓔` is open in `TM`: it is the slice at the time `1` of the domain of the flow. -/
theorem domain_isOpen : IsOpen {z : TangentBundle I M | z.snd ∈ expDomain I M z.proj} := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := (isOpen_maximalIntegralCurveFlowDomain (contMDiff_one_geodesicSpray (I := I)
    (M := M))).preimage (f := fun z : TangentBundle I M ↦ (z, (1 : ℝ)))
    (continuous_id.prodMk continuous_const)
  convert h using 1
  ext z
  rw [mem_preimage, mem_maximalIntegralCurveFlowDomain, mem_ofPred_eq, mem_expDomain_iff,
    ← maximalIntegralCurveInterval_geodesicSpray]

/-- `exp` is smooth on `𝓔`, by the smooth dependence of solutions on the initial values. -/
theorem exp_smooth : ContMDiffOn I.tangent I ∞
    (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd)
    {z | z.snd ∈ expDomain I M z.proj} := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hflow := contMDiffOn_maximalIntegralCurve (n := ⊤) (by simp)
    (contMDiff_infty_geodesicSpray (I := I) (M := M))
  have h : ContMDiffOn I.tangent I ∞ _ {z : TangentBundle I M | z.snd ∈ expDomain I M z.proj} :=
    (Bundle.contMDiff_proj (TangentSpace I : M → Type _)).comp_contMDiffOn
    (hflow.comp (f := fun z : TangentBundle I M ↦ (z, (1 : ℝ)))
      (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun z hz ↦ by
        change (z, (1 : ℝ)) ∈ maximalIntegralCurveFlowDomain (geodesicSpray I M)
        rw [mem_maximalIntegralCurveFlowDomain, maximalIntegralCurveInterval_geodesicSpray]
        exact hz))
  exact h

/-- `c_v(t) = exp_p(t v)`: the case `a = t` of the scaling at the time `1`. -/
theorem geodesic_eq_exp (p : M) (v : TangentSpace I p) (t : ℝ) :
    (t ∈ geodesicInterval I M p v ↔ t • v ∈ expDomain I M p) ∧
      (t ∈ geodesicInterval I M p v → maximalGeodesic I M p v t = riemannianExp I M p (t • v)) := by
  have h := scale p v t 1
  rw [mul_one] at h
  exact ⟨h.1.symm, fun ht ↦ (h.2 ht).symm⟩

/-- `exp_p` is smooth at each vector of its domain. -/
theorem exp_fibre_smooth {p : M} {v : TangentSpace I p} (hv : v ∈ expDomain I M p) :
    ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) v :=
  (exp_smooth.contMDiffAt (domain_isOpen.mem_nhds (show (TotalSpace.mk' E p v : TangentBundle I M) ∈
    {z : TangentBundle I M | z.snd ∈ expDomain I M z.proj} from hv))).comp v
    ((contMDiff_totalSpaceMk (n := ∞) p) v)

/-! ### Step 3: the derivative at zero -/

/-- The derivative of `exp_p` at `0` sends `v` to the velocity `v` of `t ↦ exp_p(t v)` at `0`. -/
theorem exp_deriv_zero (p : M) (v : TangentSpace I p) :
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 v = v := by
  have hd : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 :=
    (exp_fibre_smooth (zero_mem_expDomain p)).mdifferentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h1 := MDifferentiableAt.curveVelocity_comp_mfderiv (g := fun t : ℝ ↦ t • v) (t := (0 : ℝ))
    (by simpa only [zero_smul] using hd) hline
  have hev : (riemannianExp I M p ∘ fun t : ℝ ↦ t • v) =ᶠ[𝓝 0] maximalGeodesic I M p v := by
    filter_upwards [isOpen_geodesicInterval.mem_nhds
      (zero_mem_geodesicInterval (I := I) (p := p) (v := v))] with t ht
    exact ((geodesic_eq_exp p v t).2 ht).symm
  have h2 : (curveVelocity I (maximalGeodesic I M p v) 0 : E) = v := by
    have h := ((maximal_isGeodesic p v).hasMFDerivAt_zero
      (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)).mfderiv
    rw [curveVelocity_apply]
    exact (congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) h).trans (one_smul ℝ (v : E))
  have h3 : (curveVelocity I (riemannianExp I M p ∘ fun t : ℝ ↦ t • v) 0 : E) =
      curveVelocity I (maximalGeodesic I M p v) 0 := hev.curveVelocity_eq
  have h4 : (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v) v : E) = v :=
    (h1.symm.trans h3).trans h2
  rw [zero_smul] at h4
  exact h4

/-! ### Step 4: uniform neighbourhoods -/

variable (I M) in
/-- The map `F(v) = (q, exp_q(v))` for `v ∈ T_qM`. -/
def pairMap (z : TangentBundle I M) : M × M := (z.proj, riemannianExp I M z.proj z.snd)

theorem pairMap_smooth : ContMDiffOn I.tangent (I.prod I) ∞ (pairMap I M)
    {z | z.snd ∈ expDomain I M z.proj} :=
  (Bundle.contMDiff_proj (TangentSpace I)).contMDiffOn.prodMk exp_smooth

theorem pairMap_mdiff {q : M} {v : TangentSpace I q} (hv : v ∈ expDomain I M q) :
    MDifferentiableAt I.tangent (I.prod I) (pairMap I M) (TotalSpace.mk' E q v) :=
  (pairMap_smooth.contMDiffAt (domain_isOpen.mem_nhds
    (show (TotalSpace.mk' E q v : TangentBundle I M) ∈
      {z : TangentBundle I M | z.snd ∈ expDomain I M z.proj} from hv))).mdifferentiableAt (by simp)

/-- On the zero section `F(0_q) = (q, q)`, which gives the first column `(u, u)`. -/
theorem pairMap_deriv_base (p : M) (u : TangentSpace I p) :
    mfderiv I.tangent (I.prod I) (pairMap I M) (zeroSection E (TangentSpace I) p)
      (mfderiv I I.tangent (zeroSection E (TangentSpace I)) p u) = (u, u) := by
  have h0 : MDifferentiableAt I.tangent (I.prod I) (pairMap I M)
      (zeroSection E (TangentSpace I) p) := pairMap_mdiff (zero_mem_expDomain p)
  have h := mfderiv_comp_apply p h0
    (mdifferentiableAt_zeroSection ℝ (fun x : M ↦ TangentSpace I x)) u
  have hfun : pairMap I M ∘ zeroSection E (TangentSpace I) = fun x : M ↦ (id x, id x) := by
    funext x
    have h0 := maximalGeodesic_zero_velocity (I := I) x
    simp only [comp_apply, pairMap, zeroSection, riemannianExp_def, id]
    exact congrArg (Prod.mk x) (congrFun h0 1)
  have h' : mfderiv I (I.prod I) (pairMap I M ∘ zeroSection E (TangentSpace I)) p u = (u, u) := by
    rw [hfun, mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_id, mfderiv_id]
    rfl
  exact h.symm.trans h'

/-- On the fibre `F(v) = (q, exp_q(v))`, which gives the second column `(0, d(exp_q) w)`. -/
theorem pairMap_deriv_fibre {q : M} {v : TangentSpace I q} (hv : v ∈ expDomain I M q)
    (w : TangentSpace I q) :
    mfderiv I.tangent (I.prod I) (pairMap I M) (TotalSpace.mk' E q v)
      (mfderiv 𝓘(ℝ, TangentSpace I q) I.tangent (TotalSpace.mk' E q) v w) =
      (0, mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) v w) := by
  have hι : MDifferentiableAt 𝓘(ℝ, TangentSpace I q) I.tangent (TotalSpace.mk' E q) v :=
    ((contMDiff_totalSpaceMk (n := 1) q).mdifferentiable one_ne_zero) v
  have h := mfderiv_comp_apply v (pairMap_mdiff hv) hι w
  have hfun : pairMap I M ∘ TotalSpace.mk' E q = fun w ↦ (q, riemannianExp I M q w) := rfl
  have h' : mfderiv 𝓘(ℝ, TangentSpace I q) (I.prod I) (pairMap I M ∘ TotalSpace.mk' E q) v w =
      (0, mfderiv 𝓘(ℝ, TangentSpace I q) I (riemannianExp I M q) v w) := by
    rw [hfun, mfderiv_prodMk mdifferentiableAt_const
      ((exp_fibre_smooth hv).mdifferentiableAt (by simp)), mfderiv_const]
    rfl
  exact h.symm.trans h'

/-- At the zero vector the derivative of `F` is `(u, v) ↦ (u, u + v)`. It is invertible, and the
inverse function theorem applies. -/
theorem pairMap_localDiffeo (p : M) : IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ (pairMap I M)
    (zeroSection E (TangentSpace I) p) := by
  let e := TauCeti.Bundle.zeroSectionTangentEquiv (I := I) (F := E) (V := TangentSpace I) p
  refine isLocalDiffeomorphAt_of_injective_mfderiv pairMap_smooth domain_isOpen
    (zero_mem_expDomain p) BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ ↦ ?_
  obtain ⟨⟨u, v⟩, rfl⟩ := e.symm.surjective ξ
  have hmat : mfderiv I.tangent (I.prod I) (pairMap I M) (zeroSection E (TangentSpace I) p)
      (e.symm (u, v)) = (u, u + v) := by
    have h2 := pairMap_deriv_fibre (zero_mem_expDomain p) v
    rw [exp_deriv_zero] at h2
    rw [TauCeti.Bundle.zeroSectionTangentEquiv_symm_eq, map_add, pairMap_deriv_base]
    rw [TauCeti.Bundle.zeroSectionTangentEquiv_symm_inr]
    have hline : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h3 : (mfderiv 𝓘(ℝ, ℝ) I.tangent (fun t : ℝ ↦ (⟨p, t • v⟩ : TangentBundle I M)) 0 1 : E × E) =
        mfderiv 𝓘(ℝ, TangentSpace I p) I.tangent (TotalSpace.mk' E p) ((0 : ℝ) • v) v := by
      refine (curveVelocity_apply (I := I.tangent) (t := (0 : ℝ))
        (γ := fun t : ℝ ↦ (⟨p, t • v⟩ : TangentBundle I M))).symm.trans ?_
      exact MDifferentiableAt.curveVelocity_comp_mfderiv (g := fun t : ℝ ↦ t • v)
        (((contMDiff_totalSpaceMk (n := 1) p).mdifferentiable one_ne_zero) _) hline
    rw [zero_smul] at h3
    let L : E × E → E × E := fun x ↦ mfderiv I.tangent (I.prod I) (pairMap I M)
      (zeroSection E (TangentSpace I) p) x
    refine (congrArg (fun x : E × E ↦ ((u, u) : E × E) + L x) h3).trans ?_
    refine (congrArg (fun x : E × E ↦ ((u, u) : E × E) + x) h2).trans ?_
    exact Prod.ext (add_zero u) rfl
  have h0 : ((u, u + v) : TangentSpace I p × TangentSpace I p) = 0 := hmat.symm.trans hξ
  obtain ⟨hu, huv⟩ := Prod.mk_eq_zero.1 h0
  rw [hu, zero_add] at huv
  rw [hu, huv]
  exact map_zero e.symm

/-- A vector in the kernel of the derivative of `exp_q` is in the kernel of the derivative of `F`. So
`exp_q` is a local diffeomorphism where `F` is one. -/
theorem exp_localDiffeo {q : M} {v : TangentSpace I q} (hv : v ∈ expDomain I M q)
    (hF : IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ (pairMap I M) (TotalSpace.mk' E q v)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, TangentSpace I q) I ∞ (riemannianExp I M q) v := by
  have hopen : IsOpen (expDomain I M q) :=
    domain_isOpen.preimage (FiberBundle.continuous_totalSpaceMk E (TangentSpace I) q)
  refine isLocalDiffeomorphAt_of_injective_mfderiv
    (fun w hw ↦ (exp_fibre_smooth hw).contMDiffWithinAt) hopen hv
    BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  have h := pairMap_deriv_fibre hv w
  rw [hw] at h
  obtain ⟨A, hA⟩ := hF.isInvertible_mfderiv (by simp)
  rw [← hA] at h
  have h1 := A.injective (h.trans (map_zero A).symm)
  exact injective_mfderiv_totalSpaceMk q v (h1.trans (map_zero _).symm)

/-- Part (c). The vectors `v ∈ T_qM` with `q` near `p` and `|v| < ε` form a set `𝓥'` on which `F` is
a diffeomorphism, and `F(𝓥')` contains `W × W`. -/
theorem uniform (p : M) : ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ ε : ℝ, 0 < ε ∧
    (∀ q ∈ W, Metric.ball (0 : TangentSpace I q) ε ⊆ expDomain I M q ∧
      InjOn (riemannianExp I M q) (Metric.ball 0 ε) ∧
      IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I q) I ∞ (riemannianExp I M q) (Metric.ball 0 ε) ∧
      IsOpen (riemannianExp I M q '' Metric.ball 0 ε) ∧
      W ⊆ riemannianExp I M q '' Metric.ball 0 ε) ∧
    ∃ G : M × M → TangentBundle I M, ContMDiffOn (I.prod I) I.tangent ∞ G (W ×ˢ W) ∧
      ∀ q ∈ W, ∀ q' ∈ W, (G (q, q')).proj = q ∧ ‖(G (q, q')).snd‖ < ε ∧
        riemannianExp I M (G (q, q')).proj (G (q, q')).snd = q' := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨Φ, hpΦ, hΦ⟩ := pairMap_localDiffeo (I := I) (M := M) p
  -- the neighbourhood `𝓥` of the zero vector, inside the domain of `exp`
  let O : Set (TangentBundle I M) := Φ.source ∩ {z | z.snd ∈ expDomain I M z.proj}
  have hO : IsOpen O := Φ.open_source.inter domain_isOpen
  obtain ⟨ε, hε, hball⟩ := hO.exists_pos_forall_norm_le_subset_bundle
    (show zeroSection E (TangentSpace I) p ∈ O from ⟨hpΦ, zero_mem_expDomain p⟩)
  obtain ⟨W', hW'ball, hW'open, hpW'⟩ := eventually_nhds_iff.1 hball
  -- the smaller set `𝓥'`
  let V' : Set (TangentBundle I M) := TotalSpace.proj ⁻¹' W' ∩ {z | ‖z.snd‖ < ε}
  have hV'O : V' ⊆ O := fun z hz ↦ hW'ball z.proj hz.1 z.snd (le_of_lt hz.2)
  have hV' : IsOpen V' := (hW'open.preimage (FiberBundle.continuous_proj E _)).inter
    (isOpen_lt (TauCeti.continuous_norm_bundle E (TangentSpace I)) continuous_const)
  have himage : Φ '' V' ∈ 𝓝 (p, p) := by
    refine (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV'
      (fun z hz ↦ (hV'O hz).1)).mem_nhds ⟨zeroSection E (TangentSpace I) p, ⟨hpW', ?_⟩, ?_⟩
    · show ‖(0 : TangentSpace I p)‖ < ε
      rwa [norm_zero]
    · refine (hΦ hpΦ).symm.trans (congrArg (Prod.mk p) ?_)
      exact congrFun (maximalGeodesic_zero_velocity (I := I) p) 1
  obtain ⟨W₁, W₂, hW₁, hpW₁, hW₂, hpW₂, hW⟩ := mem_nhds_prod_iff'.1 himage
  refine ⟨W₁ ∩ W₂ ∩ W', (hW₁.inter hW₂).inter hW'open, ⟨⟨hpW₁, hpW₂⟩, hpW'⟩, ε, hε, ?_, ?_⟩
  · intro q hq
    have hmem (v : TangentSpace I q) (hv : v ∈ Metric.ball 0 ε) :
        (TotalSpace.mk' E q v : TangentBundle I M) ∈ O := hV'O ⟨hq.2, mem_ball_zero_iff.1 hv⟩
    have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I q) I ∞ (riemannianExp I M q)
        (Metric.ball 0 ε) := fun v ↦ exp_localDiffeo (hmem v v.2).2 ⟨Φ, (hmem v v.2).1, hΦ⟩
    refine ⟨fun v hv ↦ (hmem v hv).2, fun v hv w hw hvw ↦ ?_, hloc,
      hloc.isLocalHomeomorphOn.isOpen_image Metric.isOpen_ball, fun q' hq' ↦ ?_⟩
    · have h : Φ (TotalSpace.mk' E q v) = Φ (TotalSpace.mk' E q w) :=
        (hΦ (hmem v hv).1).symm.trans ((congrArg (Prod.mk q) hvw).trans (hΦ (hmem w hw).1))
      exact TotalSpace.mk_inj.1 (Φ.injOn (hmem v hv).1 (hmem w hw).1 h)
    · obtain ⟨⟨b, w⟩, hz', h⟩ := hW (mk_mem_prod hq.1.1 hq'.1.2)
      have hz : ‖w‖ < ε := hz'.2
      have h' := (hΦ (hV'O hz').1).trans h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
      exact ⟨w, mem_ball_zero_iff.2 hz, rfl⟩
  · refine ⟨Φ.symm, Φ.contMDiffOn_invFun.mono fun x hx ↦ ?_, fun q hq q' hq' ↦ ?_⟩
    · obtain ⟨z, hz, h⟩ := hW (mk_mem_prod hx.1.1.1 hx.2.1.2)
      have h' : Φ z = x := h
      rw [← h']
      exact Φ.map_source (hV'O hz).1
    · obtain ⟨z, hz, h⟩ := hW (mk_mem_prod hq.1.1 hq'.1.2)
      have hG : Φ.symm (q, q') = z := by rw [← h]; exact Φ.left_inv (hV'O hz).1
      have h' : pairMap I M z = (q, q') := (hΦ (hV'O hz).1).trans h
      rw [hG]
      exact ⟨congrArg Prod.fst h', hz.2, congrArg Prod.snd h'⟩

/-- Certificate of `geo.riemannian.exponential.proof`. Part (a): constant speed; the maximal geodesic
`c_v` on its open interval, and its uniqueness; the scaling, with equal domains. Part (b): the domain
of `exp` is open in `TM` and contains the zero vectors, `exp` is smooth, `c_v(t) = exp_p(tv)`, and the
derivative at `0` is the identity. Part (c): uniform neighbourhoods. -/
theorem main :
    (∀ (c : ℝ → M) (J : Set ℝ), IsGeodesicCurveOn I c J → J.OrdConnected → ∀ a ∈ J, ∀ b ∈ J,
      ‖curveVelocityWithin I c J a‖ = ‖curveVelocityWithin I c J b‖) ∧
    (∀ (p : M) (v : TangentSpace I p),
      IsOpen (geodesicInterval I M p v) ∧ (geodesicInterval I M p v).OrdConnected ∧
      IsGeodesicCurveOnFrom I (maximalGeodesic I M p v) (geodesicInterval I M p v) p v ∧
      (∀ (c : ℝ → M) (J : Set ℝ), IsOpen J → J.OrdConnected → IsGeodesicCurveOnFrom I c J p v →
        J ⊆ geodesicInterval I M p v ∧ EqOn c (maximalGeodesic I M p v) J) ∧
      ∀ a t : ℝ, (t ∈ geodesicInterval I M p (a • v) ↔ a * t ∈ geodesicInterval I M p v) ∧
        (a * t ∈ geodesicInterval I M p v →
          maximalGeodesic I M p (a • v) t = maximalGeodesic I M p v (a * t))) ∧
    (IsOpen {z : TangentBundle I M | z.snd ∈ expDomain I M z.proj} ∧
      (∀ p : M, (0 : TangentSpace I p) ∈ expDomain I M p) ∧
      ContMDiffOn I.tangent I ∞ (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.snd)
        {z | z.snd ∈ expDomain I M z.proj} ∧
      (∀ (p : M) (v : TangentSpace I p) (t : ℝ),
        (t ∈ geodesicInterval I M p v ↔ t • v ∈ expDomain I M p) ∧
        (t ∈ geodesicInterval I M p v →
          maximalGeodesic I M p v t = riemannianExp I M p (t • v))) ∧
      ∀ (p : M) (v : TangentSpace I p),
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0 v = v) ∧
    ∀ p : M, ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ ε : ℝ, 0 < ε ∧
      (∀ q ∈ W, Metric.ball (0 : TangentSpace I q) ε ⊆ expDomain I M q ∧
        InjOn (riemannianExp I M q) (Metric.ball 0 ε) ∧
        IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I q) I ∞ (riemannianExp I M q) (Metric.ball 0 ε) ∧
        IsOpen (riemannianExp I M q '' Metric.ball 0 ε) ∧
        W ⊆ riemannianExp I M q '' Metric.ball 0 ε) ∧
      ∃ G : M × M → TangentBundle I M, ContMDiffOn (I.prod I) I.tangent ∞ G (W ×ˢ W) ∧
        ∀ q ∈ W, ∀ q' ∈ W, (G (q, q')).proj = q ∧ ‖(G (q, q')).snd‖ < ε ∧
          riemannianExp I M (G (q, q')).proj (G (q, q')).snd = q' :=
  ⟨fun _ _ hc hJ _ ha _ hb ↦ speed_constant hc hJ ha hb,
    fun p v ↦ ⟨isOpen_geodesicInterval, ordConnected_geodesicInterval, maximal_isGeodesic p v,
      fun _ _ hJo hJ hc ↦ maximal_unique hJo hJ hc, scale p v⟩,
    ⟨domain_isOpen, zero_mem_expDomain, exp_smooth, geodesic_eq_exp, exp_deriv_zero⟩, uniform⟩

end Arche.Lessons.Riemannian.Exponential

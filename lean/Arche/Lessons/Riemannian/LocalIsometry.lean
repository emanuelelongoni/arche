import Arche.Lessons.Riemannian.Constant
import Arche.Lessons.Riemannian.HopfRinow
import Mathlib.Topology.Covering.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential

/-!
# Local isometries of complete manifolds are coverings

The certificate follows the three steps of the proof: a local isometry carries the exponential map
of `N` to the one of `M`; a small ball around `q` is evenly covered by the balls of the same radius
around the points over `q`; the image is open and closed. A local isometry is a smooth map whose
derivatives are invertible and preserve the inner products (`IsLocalRiemannianIsometry`).
-/

open Bundle CovariantDerivative Filter Function Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Arche.Lessons.Riemannian.LocalIsometry

section Topological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)] [IsManifold I ∞ N]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [T2Space M]
  [RiemannianBundle (fun y : M ↦ TangentSpace J y)] [IsManifold J ∞ M]
  [IsContMDiffRiemannianBundle J ∞ E' (fun y : M ↦ TangentSpace J y)]
  {F : N → M}

/-! ### Step 1: lifting geodesics -/

/-- `F` sends the geodesic `t ↦ exp_x(tv)` to a geodesic with the initial velocity `dF_x(v)`, so
`exp_{F(x)}(dF_x(v))` is defined and equal to `F(exp_x(v))`. -/
theorem exp_comm (hF : IsLocalRiemannianIsometry I J F) {x : N} {v : TangentSpace I x}
    (hv : v ∈ expDomain I N x) :
    mfderiv I J F x v ∈ expDomain J M (F x) ∧
      F (riemannianExp I N x v) = riemannianExp J M (F x) (mfderiv I J F x v) := by
  obtain ⟨h1, h2⟩ := Exponential.maximal_unique (I := J) isOpen_geodesicInterval
    ordConnected_geodesicInterval
    (hF.isGeodesicCurveOnFrom_comp (Exponential.maximal_isGeodesic (I := I) x v))
  exact ⟨h1 hv, h2 hv⟩

/-! ### Step 2: the sheets -/

/-- The sheet `U_x = {exp_x(v) : |v| < ε}`. -/
def sheet (I : ModelWithCorners ℝ E H) {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)] [IsManifold I ∞ N]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)] (ε : ℝ) (x : N) : Set N :=
  riemannianExp I N x '' Metric.ball 0 ε

variable {ε : ℝ} {q : M}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space N] [IsManifold I ∞ N]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)] [FiniteDimensional ℝ E']
  [J.Boundaryless] [T2Space M] [IsManifold J ∞ M]
  [IsContMDiffRiemannianBundle J ∞ E' (fun y : M ↦ TangentSpace J y)] in
theorem d_ball (hF : IsLocalRiemannianIsometry I J F) {x : N} {v : TangentSpace I x} :
    mfderiv I J F x v ∈ Metric.ball 0 ε ↔ v ∈ Metric.ball 0 ε := by
  rw [mem_ball_zero_iff, mem_ball_zero_iff, hF.norm_mfderiv]

/-- `F ∘ exp_x = exp_q ∘ dF_x` is injective on the ball, so `F` is injective on `U_x`. -/
theorem sheet_injOn (hF : IsLocalRiemannianIsometry I J F) (hN : ∀ x : N, expDomain I N x = univ)
    {x : N} (hq : IsNormalDomain J M (F x) (Metric.ball 0 ε)) : InjOn F (sheet I ε x) := by
  rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ h
  rw [(exp_comm hF (hN x ▸ mem_univ v)).2, (exp_comm hF (hN x ▸ mem_univ w)).2] at h
  rw [hF.mfderiv_injective x (hq.injOn ((d_ball hF).2 hv) ((d_ball hF).2 hw) h)]

/-- `F` maps `U_x` onto `U`. -/
theorem sheet_image (hF : IsLocalRiemannianIsometry I J F) (hN : ∀ x : N, expDomain I N x = univ)
    (x : N) : F '' sheet I ε x = riemannianExp J M (F x) '' Metric.ball 0 ε := by
  ext z
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, (d_ball hF).2 hv, (exp_comm hF (hN x ▸ mem_univ v)).2.symm⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, rfl⟩ := hF.mfderiv_surjective x u
    exact ⟨_, ⟨v, (d_ball hF).1 hu, rfl⟩, (exp_comm hF (hN x ▸ mem_univ v)).2⟩

/-- The derivatives of `F ∘ exp_x = exp_{F(x)} ∘ dF_x`. -/
theorem d_exp_comm (hF : IsLocalRiemannianIsometry I J F)
    (hN : ∀ x : N, expDomain I N x = univ) {x : N} (v a : TangentSpace I x) :
    TotalSpace.mk' E' (F (riemannianExp I N x v)) (mfderiv I J F (riemannianExp I N x v)
        (mfderiv 𝓘(ℝ, TangentSpace I x) I (riemannianExp I N x) v a)) =
      TotalSpace.mk' E' (riemannianExp J M (F x) (mfderiv I J F x v))
        (mfderiv 𝓘(ℝ, TangentSpace J (F x)) J (riemannianExp J M (F x)) (mfderiv I J F x v)
          (mfderiv I J F x a)) := by
  obtain ⟨A, hA⟩ := hF.exists_linearIsometryEquiv_eq_mfderiv x
  have hv : v ∈ expDomain I N x := hN x ▸ mem_univ v
  have h := Constant.chain A ((Exponential.exp_fibre_smooth hv).mdifferentiableAt (by simp))
    (hF.mdifferentiableAt _) ((Exponential.exp_fibre_smooth
      (by rw [hA]; exact (exp_comm hF hv).1)).mdifferentiableAt (by simp))
    (by rw [hA]; exact (exp_comm hF hv).2) (Eventually.of_forall fun w ↦ by
      simp only [comp_apply, hA]; exact (exp_comm hF (hN x ▸ mem_univ w)).2) a
  rwa [hA, hA] at h

/-- The derivative of `exp_x` is invertible on the ball, as the one of `F ∘ exp_x = exp_q ∘ dF_x`
is, so `U_x` is open. -/
theorem sheet_isOpen (hF : IsLocalRiemannianIsometry I J F) (hN : ∀ x : N, expDomain I N x = univ)
    {x : N} (hq : IsNormalDomain J M (F x) (Metric.ball 0 ε)) : IsOpen (sheet I ε x) := by
  have hl : IsLocalDiffeomorphOn 𝓘(ℝ, TangentSpace I x) I ∞ (riemannianExp I N x)
      (Metric.ball 0 ε) := by
    rintro ⟨v, hv⟩
    refine isLocalDiffeomorphAt_of_injective_mfderiv (s := univ)
      (fun w _ ↦ (Exponential.exp_fibre_smooth (hN x ▸ mem_univ w)).contMDiffWithinAt) isOpen_univ
      (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp) ?_ rfl
    refine (injective_iff_map_eq_zero _).2 fun a ha ↦ ?_
    have h := d_exp_comm hF hN v a
    rw [ha, map_zero] at h
    have h0 := Jacobi.mk_inj ((Jacobi.mk_zero (I := J) (exp_comm hF (hN x ▸ mem_univ v)).2).symm.trans h)
    exact hF.mfderiv_injective x (((hq.injective_mfderiv_riemannianExp ((d_ball hF).2 hv))
      (h0.symm.trans (map_zero _).symm)).trans (map_zero _).symm)
  exact hl.isLocalHomeomorphOn.isOpen_image Metric.isOpen_ball

/-- The geodesic `t ↦ exp_q((1 - t)u)` leads from `z = exp_q(u)` back to `q`, and its initial velocity
has the length `|u|`. -/
theorem back {q z : M} {u : TangentSpace J q} (hu : u ∈ expDomain J M q)
    (hz : z = riemannianExp J M q u) : ∃ a : TangentSpace J z, ‖a‖ = ‖u‖ ∧
      riemannianExp J M z a = q ∧
      TotalSpace.mk' E' z a = TotalSpace.mk' E' (riemannianExp J M q u)
        (-mfderiv 𝓘(ℝ, TangentSpace J q) J (riemannianExp J M q) u u) := by
  subst hz
  refine ⟨_, ?_, riemannianExp_neg_mfderiv_riemannianExp_radial hu, rfl⟩
  have h := Geodesics.gauss hu u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  rw [norm_neg]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- A point `y` over `U` lies in a sheet: lift the geodesic from `F(y)` to `q` and run through it
backwards. -/
theorem sheet_exhaust (hF : IsLocalRiemannianIsometry I J F)
    (hN : ∀ x : N, expDomain I N x = univ) (hq : IsNormalDomain J M q (Metric.ball 0 ε)) {y : N}
    (hy : F y ∈ riemannianExp J M q '' Metric.ball 0 ε) : ∃ x, F x = q ∧ y ∈ sheet I ε x := by
  obtain ⟨u, hu, hFy⟩ := hy
  obtain ⟨a, ha, haq, -⟩ := back (hq.subset_expDomain hu) hFy.symm
  obtain ⟨b, rfl⟩ := hF.mfderiv_surjective y a
  have hb : b ∈ expDomain I N y := hN y ▸ mem_univ b
  refine ⟨riemannianExp I N y b, (exp_comm hF hb).2.trans haq, ?_⟩
  obtain ⟨c, hc, hcy, -⟩ := back hb rfl
  refine ⟨c, ?_, hcy⟩
  rw [mem_ball_zero_iff, hc, ← hF.norm_mfderiv, ha]
  exact mem_ball_zero_iff.1 hu

omit [I.Boundaryless] [J.Boundaryless] [T2Space M] [IsManifold J ∞ M]
  [IsContMDiffRiemannianBundle J ∞ E' (fun y : M ↦ TangentSpace J y)] [FiniteDimensional ℝ E']
  [RiemannianBundle (fun y : M ↦ TangentSpace J y)] in
theorem mk_neg {z z' : M} {a : TangentSpace J z} {a' : TangentSpace J z'}
    (h : TotalSpace.mk' E' z a = TotalSpace.mk' E' z' a') :
    TotalSpace.mk' E' z (-a) = TotalSpace.mk' E' z' (-a') := by
  obtain rfl : z = z' := congrArg TotalSpace.proj h
  rw [Jacobi.mk_inj h]

/-- Two different sheets over `U` are disjoint: if `exp_x(v) = exp_{x'}(v') = y`, the geodesics
`exp_x(tv)` and `exp_{x'}(tv')` have the same image under `F`, so they have the same velocity at
`y`. -/
theorem sheet_disjoint (hF : IsLocalRiemannianIsometry I J F)
    (hN : ∀ x : N, expDomain I N x = univ) (hq : IsNormalDomain J M q (Metric.ball 0 ε)) {x x' y : N}
    (hx : F x = q) (hx' : F x' = q) (hy : y ∈ sheet I ε x) (hy' : y ∈ sheet I ε x') : x = x' := by
  obtain ⟨v, hv, hvy⟩ := hy
  obtain ⟨v', hv', hvy'⟩ := hy'
  have hvd : v ∈ expDomain I N x := hN x ▸ mem_univ v
  have hvd' : v' ∈ expDomain I N x' := hN x' ▸ mem_univ v'
  -- `dF_x(v) = dF_{x'}(v')`
  have h1 : TotalSpace.mk' E' (F x) (mfderiv I J F x v) =
      TotalSpace.mk' E' (F x') (mfderiv I J F x' v') := by
    have key : ∀ (z z' : M) (u : TangentSpace J z) (u' : TangentSpace J z'), z = q → z' = q →
        ‖u‖ < ε → ‖u'‖ < ε → riemannianExp J M z u = riemannianExp J M z' u' →
        TotalSpace.mk' E' z u = TotalSpace.mk' E' z' u' := by
      rintro z z' u u' rfl rfl hu hu' h
      rw [hq.injOn (mem_ball_zero_iff.2 hu) (mem_ball_zero_iff.2 hu') h]
    refine key _ _ _ _ hx hx' (by rw [hF.norm_mfderiv]; exact mem_ball_zero_iff.1 hv)
      (by rw [hF.norm_mfderiv]; exact mem_ball_zero_iff.1 hv') ?_
    rw [← (exp_comm hF hvd).2, ← (exp_comm hF hvd').2, hvy, hvy']
  -- the velocities at `y`
  obtain ⟨a, -, hax, hav⟩ := back hvd hvy.symm
  obtain ⟨a', -, hax', hav'⟩ := back hvd' hvy'.symm
  have h2 : ∀ (z z' : M) (u : TangentSpace J z) (u' : TangentSpace J z'),
      TotalSpace.mk' E' z u = TotalSpace.mk' E' z' u' →
      TotalSpace.mk' E' (riemannianExp J M z u)
          (mfderiv 𝓘(ℝ, TangentSpace J z) J (riemannianExp J M z) u u) =
        TotalSpace.mk' E' (riemannianExp J M z' u')
          (mfderiv 𝓘(ℝ, TangentSpace J z') J (riemannianExp J M z') u' u') := by
    intro z z' u u' h
    obtain rfl : z = z' := congrArg TotalSpace.proj h
    rw [Jacobi.mk_inj h]
  have h3 := (d_exp_comm hF hN v v).trans ((h2 _ _ _ _ h1).trans (d_exp_comm hF hN v' v').symm)
  have h4 := (Constant.mk_mfderiv (I := I) (I' := J) F hav)
  have h4' := (Constant.mk_mfderiv (I := I) (I' := J) F hav')
  rw [map_neg] at h4 h4'
  have h5 := Jacobi.mk_inj (h4.trans ((mk_neg h3).trans h4'.symm))
  rw [← hax, ← hax', hF.mfderiv_injective y h5]

/-! ### Step 3: surjectivity, and the covering -/

/-- The image of `F` is open and closed. -/
theorem surjective [Nonempty N] [PreconnectedSpace M] (hF : IsLocalRiemannianIsometry I J F)
    (hN : ∀ x : N, expDomain I N x = univ) : Surjective F := by
  have hnormal (q : M) : ∃ ε : ℝ, 0 < ε ∧ IsNormalDomain J M q (Metric.ball 0 ε) :=
    exists_isNormalDomain_ball q
  have ho : IsOpen (range F) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨ε, hε, hq⟩ := hnormal (F x)
    refine mem_of_superset hq.image_mem_nhds ?_
    rw [← sheet_image hF hN x]
    exact image_subset_range _ _
  have hc : IsClosed (range F) := by
    refine isClosed_of_closure_subset fun q hq ↦ ?_
    obtain ⟨ε, hε, hn⟩ := hnormal q
    obtain ⟨_, hz, ⟨y, rfl⟩⟩ := mem_closure_iff_nhds.1 hq _ hn.image_mem_nhds
    obtain ⟨x, hx, -⟩ := sheet_exhaust hF hN hn hz
    exact ⟨x, hx⟩
  exact range_eq_univ.1 (IsClopen.eq_univ ⟨hc, ho⟩ (range_nonempty F))

/-- `U` is evenly covered by the sheets. -/
theorem covering [Nonempty N] [PreconnectedSpace M] (hF : IsLocalRiemannianIsometry I J F)
    (hN : ∀ x : N, expDomain I N x = univ) : IsCoveringMap F := by
  intro q
  obtain ⟨ε, hε, hq⟩ := exists_isNormalDomain_ball (I := J) q
  have hsurj := surjective hF hN
  let ι : Type _ := {x : N // F x = q}
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have : Nonempty ι := (hsurj q).elim fun x hx ↦ ⟨⟨x, hx⟩⟩
  have : Nonempty (M → N) := ⟨fun _ ↦ Classical.arbitrary N⟩
  have hn (i : ι) : IsNormalDomain J M (F i.1) (Metric.ball 0 ε) := by
    obtain ⟨x, rfl⟩ := i; exact hq
  have him (i : ι) : F '' sheet I ε i.1 = riemannianExp J M q '' Metric.ball 0 ε := by
    obtain ⟨x, rfl⟩ := i; exact sheet_image hF hN x
  have hcont : Continuous F := hF.contMDiff.continuous
  refine (IsEvenlyCovered.of_trivialization (I := ι) (t := IsOpen.trivializationDiscrete
    (fun i : ι ↦ sheet I ε i.1) (riemannianExp J M q '' Metric.ball 0 ε) hq.isOpen_image
    (fun i W hW ↦ ⟨fun h ↦ (h.preimage hcont).inter (sheet_isOpen hF hN (hn i)), fun h ↦ ?_⟩)
    (fun i ↦ sheet_injOn hF hN (hn i)) (fun i ↦ (him i).ge)
    (fun i j hij ↦ disjoint_left.2 fun y hy hy' ↦
      hij (Subtype.ext (sheet_disjoint hF hN hq i.2 j.2 hy hy')))
    fun y hy ↦ ?_) hq.self_mem_image).to_isEvenlyCovered_preimage
  · have := hF.isLocalHomeomorph.isOpenMap _ h
    rwa [inter_comm, image_inter_preimage, him i, inter_eq_right.2 hW] at this
  · obtain ⟨x, hx, hy⟩ := sheet_exhaust hF hN hq hy
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hy⟩

end Topological

/-! ### The theorem -/

/-- **geo.riemannian.local-isometry.proof.** Let `F : N → M` be a local isometry between connected
Riemannian manifolds, let `N` be nonempty and complete. Then `M` is complete, and `F` is a surjective
covering. -/
theorem main {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
    [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)] [IsRiemannianManifold I N]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    [RiemannianBundle (fun y : M ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ E' (fun y : M ↦ TangentSpace J y)] [IsRiemannianManifold J M]
    [Nonempty N] [ConnectedSpace M] [CompleteSpace N] {F : N → M}
    (hF : IsLocalRiemannianIsometry I J F) :
    CompleteSpace M ∧ Surjective F ∧ IsCoveringMap F := by
  have hext := ((HopfRinow.main (I := I) (M := N)).1.out 1 2).1 ‹_›
  have hN (x : N) : expDomain I N x = univ := HopfRinow.exp_of_extend hext x
  refine ⟨?_, surjective hF hN, covering hF hN⟩
  -- `exp_p` is defined on `dF_x(T_xN) = T_pM` for `p = F(x)`
  obtain ⟨x⟩ := ‹Nonempty N›
  have : Nonempty M := ⟨F x⟩
  have h31 := (HopfRinow.main (I := J) (M := M)).1.out 3 1
  refine h31.1 ⟨F x, eq_univ_of_forall fun u ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hF.mfderiv_surjective x u
  exact (exp_comm hF (hN x ▸ mem_univ v)).1

end Arche.Lessons.Riemannian.LocalIsometry

import Arche.Lessons.Riemannian.Exponential
import TauCeti.Analysis.ODE.Nonautonomous
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ParallelFrame
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface

/-!
# Jacobi fields

The certificate follows the three steps of the proof: the linear system in a parallel orthonormal
frame, the exchange of derivatives for a family of geodesics, and the family `exp_p(t(v + sw))`.
-/

open Bundle CovariantDerivative Filter Function Manifold ODE Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal Topology

noncomputable section

namespace Arche.Lessons.Riemannian.Jacobi

/-! ### Step 1: linear systems -/

section system

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Continuous coefficients on a compact interval extend to bounded ones on the line. -/
theorem clamp {α β : ℝ} (hαβ : α ≤ β) {L : ℝ → G →L[ℝ] G} (hL : ContinuousOn L (Icc α β)) :
    ∃ L' : ℝ → G →L[ℝ] G, Continuous L' ∧ (∀ t ∈ Icc α β, L' t = L t) ∧
      ∃ K : ℝ≥0, ∀ t, LipschitzWith K (L' t) := by
  have hc : Continuous fun t ↦ L (projIcc α β hαβ t) :=
    hL.comp_continuous (continuous_subtypeVal.comp continuous_projIcc) fun t ↦ (projIcc α β hαβ t).2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  refine ⟨_, hc, fun t ht ↦ by rw [projIcc_of_mem hαβ ht], C.toNNReal, fun t ↦ ?_⟩
  exact (L (projIcc α β hαβ t)).lipschitzWith.weaken
    (NNReal.coe_le_coe.1 ((hC _ (projIcc α β hαβ t).2).trans (Real.le_coe_toNNReal C)))

/-- A linear system has a solution with given value at `τ`. -/
theorem system_exists [CompleteSpace G] {α β : ℝ} (hαβ : α ≤ β) {L : ℝ → G →L[ℝ] G}
    (hL : ContinuousOn L (Icc α β)) (τ : ℝ) (z₀ : G) :
    ∃ z : ℝ → G, z τ = z₀ ∧ ∀ t ∈ Icc α β, HasDerivAt z (L t (z t)) t := by
  obtain ⟨L', hc, he, K, hK⟩ := clamp hαβ hL
  refine ⟨nonautonomousSolution (fun t x ↦ L' t x) (fun x ↦ hc.clm_apply continuous_const) hK τ z₀,
    nonautonomousSolution_self _ _ _ _ _, fun t ht ↦ ?_⟩
  rw [← he t ht]
  exact hasDerivAt_nonautonomousSolution (fun t x ↦ L' t x) _ hK τ z₀ t

/-- A linear system has at most one solution with given value at `τ`. -/
theorem system_unique [CompleteSpace G] {α β : ℝ} {L : ℝ → G →L[ℝ] G}
    (hL : ContinuousOn L (Icc α β)) {τ : ℝ} (hτ : τ ∈ Icc α β) {y z : ℝ → G}
    (hy : ∀ t ∈ Icc α β, HasDerivWithinAt y (L t (y t)) (Icc α β) t)
    (hz : ∀ t ∈ Icc α β, HasDerivWithinAt z (L t (z t)) (Icc α β) t) (h : y τ = z τ) :
    EqOn y z (Icc α β) := by
  obtain ⟨L', hc, he, K, hK⟩ := clamp (hτ.1.trans hτ.2) hL
  have key : ∀ y : ℝ → G, (∀ t ∈ Icc α β, HasDerivWithinAt y (L t (y t)) (Icc α β) t) →
      EqOn y (nonautonomousSolution (fun t x ↦ L' t x)
        (fun x ↦ hc.clm_apply continuous_const) hK τ (y τ)) (Icc α β) := fun y hy ↦
    eqOn_nonautonomousSolution_of_hasDerivWithinAt (fun t x ↦ L' t x) _ hK ordConnected_Icc hτ
      fun t ht ↦ by rw [he t ht]; exact hy t ht
  intro t ht
  rw [key y hy ht, key z hz ht, h]

/-- The right-hand side `(x, y) ↦ (y, -a x)` of the system `x'' + a x = 0`. -/
def sys {n : ℕ} (a : Fin n → Fin n → ℝ) :
    ((Fin n → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ (z.2, fun i ↦ -∑ j, a i j * z.1 j)
      map_add' := fun x y ↦ by
        ext i
        · rfl
        · simp [mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c x ↦ by
        ext i
        · rfl
        · simp [Finset.mul_sum, mul_left_comm] }

theorem sys_apply {n : ℕ} (a : Fin n → Fin n → ℝ) (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    sys a z = (z.2, fun i ↦ -∑ j, a i j * z.1 j) := rfl

theorem sys_continuousOn {n : ℕ} {a : ℝ → Fin n → Fin n → ℝ} {s : Set ℝ}
    (ha : ∀ i j, ContinuousOn (fun t ↦ a t i j) s) : ContinuousOn (fun t ↦ sys (a t)) s := by
  refine continuousOn_clm_apply.2 fun z ↦ ?_
  simp only [sys_apply]
  exact continuousOn_const.prodMk (continuousOn_pi.2 fun i ↦
    (continuousOn_finsetSum _ fun j _ ↦ (ha i j).mul continuousOn_const).neg)

end system

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "∇" => leviCivitaConnection I M

/-- The coefficients `R(E_j, c', c', E_i)` of the Jacobi equation in a frame along `γ`. -/
def coeff (γ : ℝ → M) (P : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (i j : Fin (Module.finrank ℝ E)) : ℝ :=
  inner ℝ ((∇).curvatureTensor (γ t) (P j t) (curveVelocity I γ t) (curveVelocity I γ t)) (P i t)

/-- A parallel orthonormal frame along `γ` on `[α, β]`. -/
structure Frame (γ : ℝ → M) (α β : ℝ)
    (P : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace I (γ t)) : Prop where
  smooth : ∀ i, ∀ t ∈ Icc α β, ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (γ t) (P i t)) t
  parallel : ∀ i, ∀ t ∈ Icc α β, alongCurve (∇) γ (P i) t = 0
  basis : ∀ t ∈ Icc α β, ∃ e : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (γ t)),
    ∀ i, e i = P i t

theorem exists_frame {γ : ℝ → M} {U : Set ℝ} (hU : IsOpen U) (hγ : IsGeodesicCurveOn I γ U)
    {α β : ℝ} (hαβ : α ≤ β) (hsub : Icc α β ⊆ U) :
    ∃ P : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace I (γ t), Frame γ α β P := by
  have : FiniteDimensional ℝ (TangentSpace I (γ α)) := inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨P, -, h, hb⟩ := hγ.exists_parallel_orthonormalBasis (by rwa [hU.interior_eq])
    (left_mem_Icc.2 hαβ) (stdOrthonormalBasis ℝ (TangentSpace I (γ α)))
  exact ⟨P, fun i t ht ↦ (h i t ht).1, fun i t ht ↦ (h i t ht).2, hb⟩

omit [I.Boundaryless] [T2Space M] in
theorem vel_smooth {γ : ℝ → M} {U : Set ℝ} (hU : IsOpen U) (hγ : IsGeodesicCurveOn I γ U)
    {t : ℝ} (ht : t ∈ U) :
    ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocity I γ r)) t :=
  (hγ.contMDiffAt_infty (hU.mem_nhds ht)).contMDiffAt_curveVelocityLift (by simp)

omit [I.Boundaryless] in
theorem coeff_continuousOn {γ : ℝ → M} {U : Set ℝ} (hU : IsOpen U) (hγ : IsGeodesicCurveOn I γ U)
    {α β : ℝ} (hsub : Icc α β ⊆ U) {P : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace I (γ t)}
    (hP : Frame γ α β P) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun t ↦ coeff γ P t i j) (Icc α β) := by
  intro t ht
  have hv := vel_smooth hU hγ (hsub ht)
  have h := contMDiffAt_curvatureTensor (∇) le_rfl (hP.smooth j t ht) hv hv
  have h2 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t ↦ coeff γ P t i j) t :=
    ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := γ)
      h (hP.smooth i t ht)
  exact h2.continuousAt.continuousWithinAt

omit [I.Boundaryless] in
/-- The coordinates of a Jacobi field in a parallel orthonormal frame solve the linear system. -/
theorem coords_solve {γ : ℝ → M} {U : Set ℝ} (hU : IsOpen U) (hγ : IsGeodesicCurveOn I γ U)
    {α β : ℝ} (hsub : Icc α β ⊆ U) {P : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace I (γ t)}
    (hP : Frame γ α β P) {J : ∀ t, TangentSpace I (γ t)} (hJ : IsJacobiFieldOn I γ J (Icc α β))
    {t : ℝ} (ht : t ∈ Icc α β) :
    HasDerivWithinAt (fun r ↦ ((fun i ↦ inner ℝ (J r) (P i r),
        fun i ↦ inner ℝ (alongCurveWithin (∇) γ J (Icc α β) r) (P i r)) :
          (Fin (Module.finrank ℝ E) → ℝ) × (Fin (Module.finrank ℝ E) → ℝ)))
      (sys (coeff γ P t) (fun i ↦ inner ℝ (J t) (P i t),
        fun i ↦ inner ℝ (alongCurveWithin (∇) γ J (Icc α β) t) (P i t))) (Icc α β) t := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hmem := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hγt : MDifferentiableAt 𝓘(ℝ) I γ t :=
    (hγ.contMDiffAt_infty (hU.mem_nhds (hsub ht))).mdifferentiableAt (by simp)
  have hPd : ∀ i, MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (P i r)) t :=
    fun i ↦ (hP.smooth i t ht).mdifferentiableAt (by simp)
  have hPs := fun i ↦ TauCeti.Manifold.differentiableAt_sectionCoord γ (P i) (hPd i) hmem
  have hzero : ∀ i, alongCurveWithin (∇) γ (P i) (Icc α β) t = 0 := fun i ↦ by
    rw [alongCurveWithin_eq_alongCurve _ _ _ (hJ.uniqueDiffOn t ht) hγt (hPs i),
      hP.parallel i t ht]
  have hvel : curveVelocityWithin I γ (Icc α β) t = curveVelocity I γ t := by
    rw [← curveVelocityWithin_univ]
    exact curveVelocityWithin_subset (subset_univ _) (hJ.uniqueDiffOn t ht)
      hγt.mdifferentiableWithinAt
  obtain ⟨e, he⟩ := hP.basis t ht
  rw [sys_apply]
  refine HasDerivWithinAt.prodMk (hasDerivWithinAt_pi.2 fun i ↦ ?_)
    (hasDerivWithinAt_pi.2 fun i ↦ ?_)
  · have h := hm.hasDerivWithinAt_inner_alongCurveWithin hγt.mdifferentiableWithinAt
      (hJ.differentiableWithinAt_sectionCoord ht) (hPs i).differentiableWithinAt
    simpa only [hzero i, inner_zero_right, add_zero] using h
  · have h := hJ.hasDerivWithinAt_inner_alongCurveWithin ht (hPd i).mdifferentiableWithinAt
    refine h.congr_deriv ?_
    rw [hzero i, inner_zero_right, zero_sub, hvel]
    have hex : J t = ∑ j, inner ℝ (J t) (P j t) • P j t := by
      conv_lhs => rw [← e.sum_repr (J t)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [e.repr_apply_apply, he, real_inner_comm]
    congr 1
    conv_lhs => rw [hex]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner,
      inner_smul_left, coeff]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]

/-- Uniqueness along a geodesic that is defined on an open interval. -/
theorem unique_open {γ : ℝ → M} {U : Set ℝ} (hU : IsOpen U) (hγ : IsGeodesicCurveOn I γ U)
    {s : Set ℝ} (hs : IsPreconnected s) (hsU : s ⊆ U) {τ : ℝ} (hτ : τ ∈ s)
    {J K : ∀ t, TangentSpace I (γ t)} (hJ : IsJacobiFieldOn I γ J s) (hK : IsJacobiFieldOn I γ K s)
    (h0 : J τ = K τ) (h1 : alongCurveWithin (∇) γ J s τ = alongCurveWithin (∇) γ K s τ) :
    EqOn J K s := by
  intro t ht
  rcases eq_or_ne τ t with rfl | hne
  · exact h0
  have hsub : uIcc τ t ⊆ s := hs.ordConnected.uIcc_subset hτ ht
  have hud : UniqueDiffOn ℝ (uIcc τ t) := uniqueDiffOn_Icc (inf_lt_sup.2 hne)
  obtain ⟨P, hP⟩ := exists_frame hU hγ inf_le_sup (hsub.trans hsU)
  have hτ' : τ ∈ uIcc τ t := left_mem_uIcc
  have hsol := system_unique (sys_continuousOn (fun i j ↦ coeff_continuousOn hU hγ (hsub.trans hsU) hP i j)) hτ'
    (fun r hr ↦ coords_solve hU hγ (hsub.trans hsU) hP (hJ.mono hud hsub) hr)
    (fun r hr ↦ coords_solve hU hγ (hsub.trans hsU) hP (hK.mono hud hsub) hr) (by
      have e1 := hJ.alongCurveWithin_subset (hud τ hτ') hsub hτ'
      have e2 := hK.alongCurveWithin_subset (hud τ hτ') hsub hτ'
      simp only [uIcc] at e1 e2
      simp only [e1, e2, h0, h1])
  have ht' : t ∈ uIcc τ t := right_mem_uIcc
  obtain ⟨e, he⟩ := hP.basis t ht'
  refine e.repr.injective (PiLp.ext fun i ↦ ?_)
  have := congrFun (congrArg Prod.fst (hsol ht')) i
  rw [e.repr_apply_apply, e.repr_apply_apply, he, real_inner_comm, real_inner_comm (K t)]
  exact this

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem contDiffOn_two {x y y' : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hx : ∀ t ∈ s, HasDerivAt x (y t) t) (hy : ∀ t ∈ s, HasDerivAt y (y' t) t)
    (hy' : ContinuousOn y' s) : ContDiffOn ℝ 2 x s := by
  have h1 : ContDiffOn ℝ 1 y s := by
    rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun t ht ↦ (hy t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.2 (hy'.congr fun t ht ↦ (hy t ht).deriv)
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
  exact ⟨fun t ht ↦ (hx t ht).differentiableAt.differentiableWithinAt, by simp,
    h1.congr fun t ht ↦ (hx t ht).deriv⟩

omit [I.Boundaryless] [T2Space M] in
/-- Along a parallel frame the covariant derivative differentiates the coefficients. -/
theorem frame_sum {γ : ℝ → M} {α β : ℝ} {P : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace I (γ t)}
    (hP : Frame γ α β P) {f f' : Fin (Module.finrank ℝ E) → ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc α β)
    (hf : ∀ i, HasDerivAt (f i) (f' i t) t) :
    alongCurve (∇) γ (fun r ↦ ∑ i, f i r • P i r) t = ∑ i, f' i t • P i t := by
  have hmem := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t)
  have hPd : ∀ i, MDifferentiableAt 𝓘(ℝ) I.tangent (fun r ↦ TotalSpace.mk' E (γ r) (P i r)) t :=
    fun i ↦ (hP.smooth i t ht).mdifferentiableAt (by simp)
  rw [alongCurve_sum _ _ _ (fun i r ↦ f i r • P i r) fun i _ ↦
    TauCeti.Manifold.differentiableAt_sectionCoord γ _
      ((hf i).differentiableAt.mdifferentiableAt.smul_totalSpace (hPd i)) hmem]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [alongCurve_smul _ _ _ _ (hf i).differentiableAt
    (TauCeti.Manifold.differentiableAt_sectionCoord γ _ (hPd i) hmem), hP.parallel i t ht,
    smul_zero, add_zero, (hf i).deriv]

/-- Existence near a compact interval. -/
theorem exists_Ioo {γ : ℝ → M} {U : Set ℝ} (hU : IsOpen U) (hγ : IsGeodesicCurveOn I γ U)
    {α β τ : ℝ} (hsub : Icc α β ⊆ U) (hτ : τ ∈ Ioo α β) (a b : TangentSpace I (γ τ)) :
    ∃ J : ∀ t, TangentSpace I (γ t), IsJacobiFieldOn I γ J (Ioo α β) ∧ J τ = a ∧
      alongCurveWithin (∇) γ J (Ioo α β) τ = b := by
  have hαβ : α ≤ β := (hτ.1.trans hτ.2).le
  obtain ⟨P, hP⟩ := exists_frame hU hγ hαβ hsub
  obtain ⟨z, hz0, hz⟩ := system_exists hαβ
    (sys_continuousOn fun i j ↦ coeff_continuousOn hU hγ hsub hP i j) τ
    (fun i ↦ inner ℝ (P i τ) a, fun i ↦ inner ℝ (P i τ) b)
  have hIoo := fun {t} (ht : t ∈ Ioo α β) ↦ Ioo_subset_Icc_self ht
  have hx : ∀ i, ∀ t ∈ Icc α β, HasDerivAt (fun r ↦ (z r).1 i) ((z t).2 i) t := fun i t ht ↦
    hasDerivAt_pi.1 (hz t ht).fst i
  have hy : ∀ i, ∀ t ∈ Icc α β, HasDerivAt (fun r ↦ (z r).2 i)
      (-∑ j, coeff γ P t i j * (z t).1 j) t := fun i t ht ↦ hasDerivAt_pi.1 (hz t ht).snd i
  have hy' : ∀ i, ContinuousOn (fun t ↦ -∑ j, coeff γ P t i j * (z t).1 j) (Icc α β) := fun i ↦
    (continuousOn_finsetSum _ fun j _ ↦ (coeff_continuousOn hU hγ hsub hP i j).mul
      fun t ht ↦ (hx j t ht).continuousAt.continuousWithinAt).neg
  have hexp : ∀ t ∈ Icc α β, ∀ w : TangentSpace I (γ t), ∑ i, inner ℝ (P i t) w • P i t = w := by
    intro t ht w
    obtain ⟨e, he⟩ := hP.basis t ht
    conv_rhs => rw [← e.sum_repr w]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [e.repr_apply_apply, he]
  let J : ∀ t, TangentSpace I (γ t) := fun t ↦ ∑ i, (z t).1 i • P i t
  have hD : ∀ t ∈ Ioo α β, alongCurveWithin (∇) γ J (Ioo α β) t = ∑ i, (z t).2 i • P i t :=
    fun t ht ↦ by
      rw [alongCurveWithin_of_mem_nhds _ _ _ (Ioo_mem_nhds ht.1 ht.2)]
      exact frame_sum hP (f' := fun i t ↦ (z t).2 i) (hIoo ht) fun i ↦ hx i t (hIoo ht)
  refine ⟨J, ⟨hγ.mono isOpen_Ioo.uniqueDiffOn (Ioo_subset_Icc_self.trans hsub), ?_, ?_⟩, ?_, ?_⟩
  · refine ContMDiffOn.sum_sectionAlong _ (fun i t ↦ (z t).1 i • P i t)
      (hγ.contMDiffOn.mono (Ioo_subset_Icc_self.trans hsub)) fun i _ ↦ ?_
    refine ContMDiffOn.smul_totalSpace (contMDiffOn_iff_contDiffOn.2 (contDiffOn_two isOpen_Ioo
      (fun t ht ↦ hx i t (hIoo ht)) (fun t ht ↦ hy i t (hIoo ht))
      ((hy' i).mono Ioo_subset_Icc_self))) fun t ht ↦
        ((hP.smooth i t (hIoo ht)).of_le (by simp)).contMDiffWithinAt
  · intro t ht
    have hn := Ioo_mem_nhds ht.1 ht.2
    rw [alongCurveWithin_congr _ _ _ (mem_of_superset self_mem_nhdsWithin hD) (hD t ht),
      alongCurveWithin_of_mem_nhds _ _ _ hn, curveVelocityWithin_of_mem_nhds hn,
      frame_sum hP (f' := fun i t ↦ -∑ j, coeff γ P t i j * (z t).1 j) (hIoo ht)
        fun i ↦ hy i t (hIoo ht)]
    rw [← hexp t (hIoo ht) ((∇).curvatureTensor (γ t) (J t) (curveVelocity I γ t)
      (curveVelocity I γ t)), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← add_smul]
    convert zero_smul ℝ _
    simp only [J, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
      inner_smul_right, coeff]
    rw [neg_add_eq_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, real_inner_comm]
  · simp only [J, hz0]
    exact hexp τ (hIoo hτ) a
  · rw [hD τ hτ]
    simp only [hz0]
    exact hexp τ (hIoo hτ) b

/-- Existence along a geodesic on an open interval: the solutions on compact pieces agree. -/
theorem exists_open {γ : ℝ → M} {U : Set ℝ} (hU : IsOpen U) (hγ : IsGeodesicCurveOn I γ U)
    (hUc : IsPreconnected U) {τ : ℝ} (hτ : τ ∈ U) (a b : TangentSpace I (γ τ)) :
    ∃ J : ∀ t, TangentSpace I (γ t), IsJacobiFieldOn I γ J U ∧ J τ = a ∧
      alongCurveWithin (∇) γ J U τ = b := by
  have hex : ∀ t ∈ U, ∃ α β : ℝ, Icc α β ⊆ U ∧ τ ∈ Ioo α β ∧ t ∈ Ioo α β := by
    intro t ht
    obtain ⟨α, hα, hα'⟩ : ∃ α < min τ t, α ∈ U := by
      obtain ⟨α, hα, h⟩ := (mem_nhdsLE_iff_exists_Ioc_subset.1 (mem_nhdsWithin_of_mem_nhds
        (hU.mem_nhds (show min τ t ∈ U by rcases min_choice τ t with h | h <;> rwa [h]))))
      exact ⟨(α + min τ t) / 2, by rw [mem_Iio] at hα; linarith,
        h ⟨by rw [mem_Iio] at hα; linarith, by rw [mem_Iio] at hα; linarith⟩⟩
    obtain ⟨β, hβ, hβ'⟩ : ∃ β > max τ t, β ∈ U := by
      obtain ⟨β, hβ, h⟩ := (mem_nhdsGE_iff_exists_Ico_subset.1 (mem_nhdsWithin_of_mem_nhds
        (hU.mem_nhds (show max τ t ∈ U by rcases max_choice τ t with h | h <;> rwa [h]))))
      exact ⟨(β + max τ t) / 2, by rw [mem_Ioi] at hβ; linarith,
        h ⟨by rw [mem_Ioi] at hβ; linarith, by rw [mem_Ioi] at hβ; linarith⟩⟩
    exact ⟨α, β, hUc.Icc_subset hα' hβ', ⟨(lt_min_iff.1 hα).1, (max_lt_iff.1 hβ).1⟩,
      ⟨(lt_min_iff.1 hα).2, (max_lt_iff.1 hβ).2⟩⟩
  choose! α β hsub hτm htm using hex
  have hsol := fun t (ht : t ∈ U) ↦ exists_Ioo hU hγ (hsub t ht) (hτm t ht) a b
  choose! J hJ hJ0 hJ1 using hsol
  -- two of the solutions agree where both are defined
  have hagree : ∀ t ∈ U, ∀ r ∈ Ioo (α t) (β t), J r r = J t r := by
    intro t ht r hr
    have hrU : r ∈ U := hsub t ht (Ioo_subset_Icc_self hr)
    set s := Ioo (α r) (β r) ∩ Ioo (α t) (β t)
    have hso : IsOpen s := isOpen_Ioo.inter isOpen_Ioo
    have hsc : IsPreconnected s := (ordConnected_Ioo.inter ordConnected_Ioo).isPreconnected
    have hτs : τ ∈ s := ⟨hτm r hrU, hτm t ht⟩
    refine unique_open hU hγ hsc (inter_subset_left.trans
      (Ioo_subset_Icc_self.trans (hsub r hrU))) hτs ((hJ r hrU).mono hso.uniqueDiffOn
        inter_subset_left) ((hJ t ht).mono hso.uniqueDiffOn inter_subset_right)
      (by rw [hJ0 r hrU, hJ0 t ht]) ?_ ⟨htm r hrU, hr⟩
    rw [(hJ r hrU).alongCurveWithin_subset (hso.uniqueDiffOn τ hτs) inter_subset_left hτs,
      (hJ t ht).alongCurveWithin_subset (hso.uniqueDiffOn τ hτs) inter_subset_right hτs,
      hJ1 r hrU, hJ1 t ht]
  have hloc : ∀ t ∈ U, IsJacobiFieldOn I γ (fun r ↦ J r r) (Ioo (α t) (β t)) := fun t ht ↦
    (hJ t ht).congr (hagree t ht)
  have hD : ∀ t ∈ U, ∀ r ∈ Ioo (α t) (β t),
      alongCurveWithin (∇) γ (fun r ↦ J r r) U r =
        alongCurveWithin (∇) γ (fun r ↦ J r r) (Ioo (α t) (β t)) r := fun t ht r hr ↦ by
    rw [alongCurveWithin_of_mem_nhds _ _ _ (hU.mem_nhds (hsub t ht (Ioo_subset_Icc_self hr))),
      alongCurveWithin_of_mem_nhds _ _ _ (Ioo_mem_nhds hr.1 hr.2)]
  refine ⟨fun r ↦ J r r, ⟨hγ, fun t ht ↦ ?_, fun t ht ↦ ?_⟩, hJ0 τ hτ, ?_⟩
  · exact (((hloc t ht).contMDiffOn t (htm t ht)).contMDiffAt
      (Ioo_mem_nhds (htm t ht).1 (htm t ht).2)).contMDiffWithinAt
  · have hn := Ioo_mem_nhds (htm t ht).1 (htm t ht).2
    have he := (hloc t ht).equation t (htm t ht)
    rw [curveVelocityWithin_of_mem_nhds hn, alongCurveWithin_of_mem_nhds _ _ _ hn] at he
    rw [curveVelocityWithin_of_mem_nhds (hU.mem_nhds ht),
      alongCurveWithin_of_mem_nhds _ _ _ (hU.mem_nhds ht),
      alongCurve_congr _ _ _ (mem_of_superset hn (hD t ht))]
    exact he
  · rw [hD τ hτ τ (hτm τ hτ), alongCurveWithin_congr _ _ _ (mem_of_superset self_mem_nhdsWithin
      (hagree τ hτ)) (hagree τ hτ τ (hτm τ hτ)), hJ1 τ hτ]

/-! Transport of fields between two curves that agree on `s`. -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem move {x y : M} (h : x = y) (a : TangentSpace I y) : ∃ a' : TangentSpace I x,
    TotalSpace.mk' E x a' = TotalSpace.mk' E y a := by
  subst h
  exact ⟨a, rfl⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem move_field {γ δ : ℝ → M} {s : Set ℝ} (h : EqOn δ γ s) (V : ∀ t, TangentSpace I (γ t)) :
    ∃ W : ∀ t, TangentSpace I (δ t), ∀ r ∈ s,
      TotalSpace.mk' E (δ r) (W r) = TotalSpace.mk' E (γ r) (V r) := by
  have (r : ℝ) : ∃ w : TangentSpace I (δ r), r ∈ s →
      TotalSpace.mk' E (δ r) w = TotalSpace.mk' E (γ r) (V r) := by
    by_cases hr : r ∈ s
    · obtain ⟨w, hw⟩ := move (h hr) (V r)
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨0, fun h ↦ absurd h hr⟩
  choose W hW using this
  exact ⟨W, hW⟩

omit [I.Boundaryless] [T2Space M] in
theorem move_deriv {γ δ : ℝ → M} {s : Set ℝ} {V : ∀ t, TangentSpace I (γ t)}
    {W : ∀ t, TangentSpace I (δ t)}
    (h : ∀ r ∈ s, TotalSpace.mk' E (δ r) (W r) = TotalSpace.mk' E (γ r) (V r)) {r : ℝ}
    (hr : r ∈ s) : TotalSpace.mk' E (δ r) (alongCurveWithin (∇) δ W s r) =
      TotalSpace.mk' E (γ r) (alongCurveWithin (∇) γ V s r) := by
  have hcurve : EqOn δ γ s := fun r hr ↦ congrArg TotalSpace.proj (h r hr)
  have hheq : ∀ r ∈ s, HEq (W r) (V r) := fun r hr ↦ (TotalSpace.ext_iff.mp (h r hr)).2
  exact TotalSpace.ext_iff.mpr ⟨hcurve hr, alongCurveWithin_congr_heq _ W
    (hcurve.eventuallyEq_of_mem self_mem_nhdsWithin) (hcurve hr)
    (mem_of_superset self_mem_nhdsWithin hheq) (hheq r hr)⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem mk_inj {x : M} {a b : TangentSpace I x}
    (h : TotalSpace.mk' E x a = TotalSpace.mk' E x b) :
    a = b := eq_of_heq (TotalSpace.ext_iff.mp h).2

/-- **Step 1, uniqueness**: a Jacobi field is determined by its value and derivative. -/
theorem unique {c : ℝ → M} {S : Set ℝ} (hS : IsPreconnected S) (hc : IsGeodesicCurveOn I c S)
    {τ : ℝ} (hτ : τ ∈ S) {J K : ∀ t, TangentSpace I (c t)} (hJ : IsJacobiFieldOn I c J S)
    (hK : IsJacobiFieldOn I c K S) (h0 : J τ = K τ)
    (h1 : alongCurveWithin (∇) c J S τ = alongCurveWithin (∇) c K S τ) : EqOn J K S := by
  obtain ⟨U, hU, hUc, hSU, δ, hδ, he⟩ := hc.exists_isOpen_isPreconnected_superset hS
  obtain ⟨J', hJ'⟩ := move_field he J
  obtain ⟨K', hK'⟩ := move_field he K
  have h := unique_open hU hδ hS hSU hτ (hJ.congr_totalSpace hJ') (hK.congr_totalSpace hK')
    (mk_inj (by rw [hJ' τ hτ, hK' τ hτ, h0]))
    (mk_inj (by rw [move_deriv hJ' hτ, move_deriv hK' hτ, h1]))
  exact fun t ht ↦ mk_inj (by rw [← hJ' t ht, ← hK' t ht, h ht])

/-- **Step 1, existence**: the value and the derivative at one parameter can be prescribed. -/
theorem existence {c : ℝ → M} {S : Set ℝ} (hS : IsPreconnected S) (hc : IsGeodesicCurveOn I c S)
    {τ : ℝ} (hτ : τ ∈ S) (a b : TangentSpace I (c τ)) :
    ∃ J : ∀ t, TangentSpace I (c t), IsJacobiFieldOn I c J S ∧ J τ = a ∧
      alongCurveWithin (∇) c J S τ = b := by
  obtain ⟨U, hU, hUc, hSU, δ, hδ, he⟩ := hc.exists_isOpen_isPreconnected_superset hS
  obtain ⟨a', ha⟩ := move (he hτ) a
  obtain ⟨b', hb⟩ := move (he hτ) b
  obtain ⟨J', hJ', h0, h1⟩ := exists_open hU hδ hUc (hSU hτ) a' b'
  obtain ⟨J, hJ⟩ := move_field he.symm J'
  refine ⟨J, (hJ'.mono hc.uniqueDiffOn hSU).congr_totalSpace hJ,
    mk_inj (by rw [hJ τ hτ, h0, ha]), mk_inj ?_⟩
  rw [move_deriv hJ hτ, hJ'.alongCurveWithin_subset (hc.uniqueDiffOn τ hτ) hSU hτ, h1, hb]

omit [I.Boundaryless] in
/-- **Step 1, perpendicular fields**: `⟨J, c'⟩` is a linear function of the parameter. -/
theorem perpendicular {c : ℝ → M} {S : Set ℝ} (hS : IsPreconnected S)
    {τ : ℝ} (hτ : τ ∈ S) {J : ∀ t, TangentSpace I (c t)} (hJ : IsJacobiFieldOn I c J S)
    (h0 : inner ℝ (J τ) (curveVelocityWithin I c S τ) = 0)
    (h1 : inner ℝ (alongCurveWithin (∇) c J S τ) (curveVelocityWithin I c S τ) = 0) {t : ℝ}
    (ht : t ∈ S) : inner ℝ (J t) (curveVelocityWithin I c S t) = 0 := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hc := hJ.isGeodesicCurveOn
  have hconst : ∀ f : ℝ → ℝ, (∀ r ∈ S, HasDerivWithinAt f 0 S r) → f τ = 0 → ∀ r ∈ S, f r = 0 := by
    intro f hf h r hr
    rw [← h]
    refine (Real.convex_iff_isPreconnected.2 hS).is_const_of_fderivWithin_eq_zero
      (𝕜 := ℝ) (fun r hr ↦ (hf r hr).differentiableWithinAt) (fun r hr ↦ ?_) hr hτ
    simpa using (hf r hr).hasFDerivWithinAt.fderivWithin (hc.uniqueDiffOn r hr)
  have hvd : ∀ r ∈ S, MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun r ↦ TotalSpace.mk' E (c r) (curveVelocityWithin I c S r)) S r := fun r hr ↦
    (hc.contMDiffOn_curveVelocityLiftWithin_infty r hr).mdifferentiableWithinAt (by simp)
  have hacc : ∀ r ∈ S, alongCurveWithin (∇) c (curveVelocityWithin I c S) S r = 0 :=
    fun r hr ↦ hc.accelerationWithin_eq_zero r hr
  have hslope := hconst (fun r ↦ inner ℝ (alongCurveWithin (∇) c J S r)
    (curveVelocityWithin I c S r)) (fun r hr ↦ by
      refine (hJ.hasDerivWithinAt_inner_alongCurveWithin hr (hvd r hr)).congr_deriv ?_
      rw [hacc r hr, inner_zero_right, hm.inner_curvatureTensor_self_eq_zero, sub_zero]) h1
  refine hconst (fun r ↦ inner ℝ (J r) (curveVelocityWithin I c S r)) (fun r hr ↦ ?_) h0 t ht
  refine (hm.hasDerivWithinAt_inner_alongCurveWithin (hc.mdifferentiableOn r hr)
    (hJ.differentiableWithinAt_sectionCoord hr)
    (TauCeti.Manifold.differentiableWithinAt_sectionCoord c _ (hvd r hr)
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (c r)))).congr_deriv ?_
  rw [hacc r hr, inner_zero_right, add_zero]
  exact hslope r hr

/-! ### Step 2: families of geodesics -/

theorem subset_closure_interior {S : Set ℝ} (hS : IsPreconnected S) (hu : UniqueDiffOn ℝ S) :
    S ⊆ closure (interior S) := by
  intro t ht
  have hne : (interior S).Nonempty := by
    obtain ⟨r, hr, hne⟩ := (accPt_iff_frequently.1
      (uniqueDiffWithinAt_iff_accPt.1 (hu t ht))).exists
    obtain ⟨m, hm⟩ := nonempty_Ioo.2 (inf_lt_sup.2 hr)
    exact ⟨m, interior_maximal (Ioo_subset_Icc_self.trans (hS.ordConnected.uIcc_subset hne ht))
      isOpen_Ioo hm⟩
  rw [(Real.convex_iff_isPreconnected.2 hS).closure_interior_eq_closure_of_nonempty_interior hne]
  exact subset_closure ht

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The variation field `∂_s f(0, t)` of a smooth family is smooth, up to the ends of `S`. -/
theorem variation_smooth {f : ℝ → ℝ → M} {ε : ℝ} (hε : 0 < ε) {S : Set ℝ} (hu : UniqueDiffOn ℝ S)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ f z.1 z.2) (Ioo (-ε) ε ×ˢ S)) :
    ContMDiffOn 𝓘(ℝ) I.tangent ∞
      (fun t ↦ TotalSpace.mk' E (f 0 t) (curveVelocity I (fun s ↦ f s t) 0)) S := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hud : UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) (Ioo (-ε) ε ×ˢ S) :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 (isOpen_Ioo.uniqueDiffOn.prod hu)
  have hT := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hud
  have hι : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun t : ℝ ↦ (⟨((0 : ℝ), t), ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
    (TauCeti.contMDiff_tangentBundle_mk_const ((1 : ℝ), (0 : ℝ))).comp
      (contMDiff_iff_contDiff.2 (contDiff_prodMk_right (0 : ℝ)))
  refine (hT.comp hι.contMDiffOn fun t ht ↦ ⟨h0, ht⟩).congr fun t ht ↦ ?_
  have hd := ((hf (0, t) ⟨h0, ht⟩).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hl : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ ↦ (s, t)) 0
      (ContinuousLinearMap.inl ℝ ℝ ℝ) := (hasFDerivAt_prodMk_left (0 : ℝ) t).hasMFDerivAt
  have hc : HasMFDerivAt 𝓘(ℝ) I (fun s ↦ f s t) 0 _ :=
    (hd.comp (0 : ℝ) hl.hasMFDerivWithinAt
      (show Ioo (-ε) ε ⊆ (fun s : ℝ ↦ (s, t)) ⁻¹' (Ioo (-ε) ε ×ˢ S) from fun s hs ↦ ⟨hs, ht⟩)).hasMFDerivAt
      (isOpen_Ioo.mem_nhds h0)
  rw [curveVelocity_apply, hc.mfderiv]
  rfl

omit [I.Boundaryless] in
/-- **Step 2**: the variation field of a smooth family of geodesics is a Jacobi field. -/
theorem family {f : ℝ → ℝ → M} {ε : ℝ} (hε : 0 < ε) {S : Set ℝ} (hS : IsPreconnected S)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ f z.1 z.2) (Ioo (-ε) ε ×ˢ S))
    (hg : ∀ s ∈ Ioo (-ε) ε, IsGeodesicCurveOn I (f s) S) :
    IsJacobiFieldOn I (f 0) (fun t ↦ curveVelocity I (fun s ↦ f s t) 0) S := by
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hu := (hg 0 h0).uniqueDiffOn
  have hJ := variation_smooth hε hu hf
  have htor : (∇).IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨hg 0 h0, hJ.of_le (by simp), ?_⟩
  -- the equation at interior parameters, by the exchange of derivatives
  have hin : ∀ t ∈ interior S, alongCurveWithin (∇) (f 0)
        (alongCurveWithin (∇) (f 0) (fun t ↦ curveVelocity I (fun s ↦ f s t) 0) S) S t +
      (∇).curvatureTensor (f 0 t) (curveVelocity I (fun s ↦ f s t) 0)
        (curveVelocityWithin I (f 0) S t) (curveVelocityWithin I (f 0) S t) = 0 := by
    intro t ht
    have hft : ∀ r ∈ interior S, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ f z.1 z.2) (0, r) :=
      fun r hr ↦ hf.contMDiffAt (prod_mem_nhds (isOpen_Ioo.mem_nhds h0) (mem_interior_iff_mem_nhds.1 hr))
    have hSt := mem_interior_iff_mem_nhds.1 ht
    -- `D_t S = D_s T`
    have hexch : ∀ᶠ r in 𝓝 t,
        alongCurveWithin (∇) (f 0) (fun t ↦ curveVelocity I (fun s ↦ f s t) 0) S r =
          alongCurve (∇) (fun s ↦ f s r) (fun s ↦ curveVelocity I (f s) r) 0 := by
      filter_upwards [isOpen_interior.mem_nhds ht] with r hr
      rw [alongCurveWithin_of_mem_nhds _ _ _ (mem_interior_iff_mem_nhds.1 hr)]
      exact alongCurve_curveVelocity_comm _ htor (f := f) ((hft r hr).of_le (by simp))
    -- `D_t T = 0`
    have hgeo : ∀ᶠ s in 𝓝 (0 : ℝ),
        alongCurve (∇) (f s) (fun r ↦ curveVelocity I (f s) r) t = (0 : TangentSpace I (f s t)) := by
      filter_upwards [isOpen_Ioo.mem_nhds h0] with s hs
      have := (hg s hs).accelerationWithin_eq_zero t (interior_subset ht)
      rwa [accelerationWithin_of_mem_nhds _ _ hSt, acceleration_def] at this
    have hcurv := alongCurve_alongCurve_sub_alongCurve_alongCurve (∇)
      (W := fun s t ↦ curveVelocity I (f s) t)
      ((hft t ht).contMDiffAt_curveVelocity_snd (m := 2) (by norm_cast))
    rw [alongCurve_congr _ (fun s ↦ f s t) _ hgeo, alongCurve_zero, zero_sub,
      neg_eq_iff_eq_neg] at hcurv
    rw [alongCurveWithin_of_mem_nhds _ _ _ hSt, alongCurve_congr _ _ _ hexch, hcurv,
      curveVelocityWithin_of_mem_nhds hSt, neg_add_cancel]
  -- both sides are continuous up to the ends of `S`
  let Q : ∀ t, TangentSpace I (f 0 t) := fun t ↦ alongCurveWithin (∇) (f 0)
        (alongCurveWithin (∇) (f 0) (fun t ↦ curveVelocity I (fun s ↦ f s t) 0) S) S t +
      (∇).curvatureTensor (f 0 t) (curveVelocity I (fun s ↦ f s t) 0)
        (curveVelocityWithin I (f 0) S t) (curveVelocityWithin I (f 0) S t)
  have hvel := (hg 0 h0).contMDiffOn_curveVelocityLiftWithin_infty
  have hQ : ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (f 0 t) (Q t)) S :=
    (contMDiffOn_alongCurveWithin_leviCivitaConnection (m := ∞) (k := ∞) (by simp) (by simp) hu
      (contMDiffOn_alongCurveWithin_leviCivitaConnection (m := ∞) (k := ∞) (by simp) (by simp) hu
        (by simpa using hJ))).add_sectionAlong
      (contMDiffOn_curvatureTensor (∇) le_rfl hJ hvel hvel)
  have hn : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t ↦ (inner ℝ (Q t) (Q t) : ℝ)) S :=
    ContMDiffOn.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := f 0) hQ hQ
  have hzero : EqOn (fun t ↦ (inner ℝ (Q t) (Q t) : ℝ)) 0 S :=
    EqOn.of_subset_closure (fun t ht ↦ by
      have : Q t = 0 := hin t ht
      simp [this]) hn.continuousOn continuousOn_const interior_subset
      (subset_closure_interior hS hu)
  exact fun t ht ↦ inner_self_eq_zero.1 (hzero ht)

/-! ### Step 3: the exponential map -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
theorem mk_zero {x y : M} (h : x = y) :
    TotalSpace.mk' E x (0 : TangentSpace I x) = TotalSpace.mk' E y (0 : TangentSpace I y) := by
  subst h
  rfl

omit [I.Boundaryless] [T2Space M] in
theorem dexp_zero {p : M} (u z : TangentSpace I p) (hz : z = 0) :
    TotalSpace.mk' E (riemannianExp I M p u)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u z) =
      TotalSpace.mk' E (riemannianExp I M p u) (0 : TangentSpace I (riemannianExp I M p u)) := by
  subst hz
  exact congrArg _ (map_zero (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) u))

/-- The family `f(s, t) = exp_p(t(v + sw))` for small `|s|` and `t` between `0` and `t₁`. Its
variation field is `d(exp_p)_{tv}(tw)`, a Jacobi field with the initial data `(0, w)`. -/
theorem exp_family (p : M) (v w : TangentSpace I p) {t₁ : ℝ} (h1 : t₁ ≠ 0)
    (ht₁ : t₁ ∈ geodesicInterval I M p v) :
    ∃ (γ : ℝ → M) (J : ∀ t, TangentSpace I (γ t)), IsJacobiFieldOn I γ J (uIcc 0 t₁) ∧
      (∀ t ∈ uIcc 0 t₁, TotalSpace.mk' E (γ t) (J t) =
        TotalSpace.mk' E (riemannianExp I M p (t • v))
          (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (t • v) (t • w))) ∧
      TotalSpace.mk' E (γ 0) (alongCurveWithin (∇) γ J (uIcc 0 t₁) 0) = TotalSpace.mk' E p w := by
  let f : ℝ → ℝ → M := fun s t ↦ riemannianExp I M p (t • (v + s • w))
  have hf : ∀ s t, f s t = riemannianExp I M p (t • (v + s • w)) := fun _ _ ↦ rfl
  have hud : UniqueDiffOn ℝ (uIcc 0 t₁) := uniqueDiffOn_Icc (inf_lt_sup.2 h1.symm)
  have hT : ∀ t ∈ uIcc 0 t₁, t ∈ geodesicInterval I M p v := fun t ht ↦
    isPreconnected_geodesicInterval.ordConnected.uIcc_subset zero_mem_geodesicInterval ht₁ ht
  -- the domain of `exp` is open and the interval is compact
  have hopen : IsOpen {z : ℝ × ℝ | z.2 • (v + z.1 • w) ∈ expDomain I M p} :=
    (isOpen_expDomain (I := I) (M := M) p).preimage (by fun_prop)
  obtain ⟨A, B, hA, -, h0A, hB, hAB⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_uIcc (a := (0 : ℝ)) (b := t₁)) hopen (by
      rintro ⟨s, t⟩ ⟨hs, ht⟩
      obtain rfl : s = 0 := hs
      simpa using ((Exponential.geodesic_eq_exp p v t).1).1 (hT t ht))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hA 0 (h0A rfl)
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
  have hdom : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ uIcc 0 t₁, t • (v + s • w) ∈ expDomain I M p :=
    fun s hs t ht ↦ hAB (mk_mem_prod (hball hs) (hB ht))
  have hsm : ∀ s ∈ Ioo (-ε) ε, ∀ t ∈ uIcc 0 t₁,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ f z.1 z.2) (s, t) := fun s hs t ht ↦
    contMDiffAt_radialVariation hf (hdom s hs t ht)
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have h0T : (0 : ℝ) ∈ uIcc 0 t₁ := left_mem_uIcc
  have hJ := family hε isPreconnected_uIcc
    (fun z hz ↦ (hsm z.1 hz.1 z.2 hz.2).contMDiffWithinAt) fun s hs ↦ by
      have hsub : uIcc 0 t₁ ⊆ geodesicInterval I M p (v + s • w) := fun t ht ↦
        ((Exponential.geodesic_eq_exp p _ t).1).2 (hdom s hs t ht)
      exact ((Exponential.maximal_isGeodesic p (v + s • w)).isGeodesicCurveOn.mono hud hsub).congr
        fun t ht ↦ ((Exponential.geodesic_eq_exp p _ t).2 (hsub ht)).symm
  refine ⟨f 0, _, hJ, fun t ht ↦ ?_, ?_⟩
  · have hx : f 0 t = riemannianExp I M p (t • v) := by simp [f]
    exact TotalSpace.ext_iff.mpr ⟨hx, heq_of_eq (variationField_radialVariation hf (hT t ht))⟩
  · -- `J'(0) = D_s ∂_t f(0, 0) = w`, as `∂_t f(s, 0) = v + sw` lies in the fixed space `T_pM`
    have htor : (∇).IsTorsionFree :=
      (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I)
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have hs0 := hsm 0 h0 0 h0T
    have hswap : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ f z.2 z.1) (0, 0) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) (f := fun z : ℝ × ℝ ↦ (z.2, z.1))
        (g := fun z : ℝ × ℝ ↦ f z.1 z.2) ((0 : ℝ), (0 : ℝ)) hs0 (contMDiff_iff_contDiff.mpr
        (by fun_prop : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ (z.2, z.1))).contMDiffAt
    have hlift : ContMDiffAt 𝓘(ℝ) I.tangent 1
        (fun r ↦ TotalSpace.mk' E (f 0 r) (curveVelocity I (fun q ↦ f q r) 0)) 0 :=
      ContMDiffAt.contMDiffAt_curveVelocity_snd_slice (f := fun a b ↦ f b a) hswap
        (by norm_cast)
    have hcurve : MDifferentiableAt 𝓘(ℝ) I (f 0) 0 :=
      ((contMDiff_proj (TangentSpace I)).contMDiffAt.comp (0 : ℝ) hlift).mdifferentiableAt
        (by simp)
    rw [alongCurveWithin_eq_alongCurve _ _ _ (hud 0 h0T) hcurve
      (TauCeti.Manifold.differentiableAt_sectionCoord _ _ (hlift.mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (f 0 0))),
      alongCurve_curveVelocity_comm _ htor (f := f) (hs0.of_le (by simp))]
    have hvel (q : ℝ) : (curveVelocity I (f q) 0 : TangentSpace I p) = v + q • w :=
      curveVelocity_riemannianExp_smul_zero p (v + q • w)
    have hp : ∀ q, f q 0 = p := fun q ↦ by simp [f]
    refine TotalSpace.ext_iff.mpr ⟨hp 0, heq_of_eq ?_⟩
    rw [funext hp]
    exact (alongCurve_congr _ (fun _ ↦ p) (fun q ↦ curveVelocity I (f q) 0)
      (W := fun q : ℝ ↦ (v + q • w : TangentSpace I p)) (Eventually.of_forall hvel)).trans
        (alongCurve_const_of_hasDerivAt _ p
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v))

/-- A geodesic is `t ↦ exp_p(tv)` on its interval. -/
theorem geodesic_exp {c : ℝ → M} {S : Set ℝ} (hS : IsPreconnected S) (h0 : (0 : ℝ) ∈ S)
    (hc : IsGeodesicCurveOn I c S) {t : ℝ} (ht : t ∈ S) :
    t ∈ geodesicInterval I M (c 0) (curveVelocityWithin I c S 0) ∧
      riemannianExp I M (c 0) (t • curveVelocityWithin I c S 0) = c t := by
  have h1 := hc.sub_mem_geodesicInterval_of_isPreconnected hS h0 ht
  have h2 := hc.maximalGeodesic_sub_eq_of_isPreconnected hS h0 ht
  rw [sub_zero] at h1 h2
  exact ⟨h1, by rw [← h2, (Exponential.geodesic_eq_exp _ _ t).2 h1]⟩

/-- **Step 3**: the Jacobi field with `J(0) = 0` and `J'(0) = w` is `d(exp_p)_{tv}(tw)`. -/
theorem exp_formula {c : ℝ → M} {S : Set ℝ} (hS : IsPreconnected S) (h0 : (0 : ℝ) ∈ S)
    {J : ∀ t, TangentSpace I (c t)} (hJ : IsJacobiFieldOn I c J S) (hJ0 : J 0 = 0) {t : ℝ}
    (ht : t ∈ S) :
    TotalSpace.mk' E (c t) (J t) =
      TotalSpace.mk' E (riemannianExp I M (c 0) (t • curveVelocityWithin I c S 0))
        (mfderiv 𝓘(ℝ, TangentSpace I (c 0)) I (riemannianExp I M (c 0))
          (t • curveVelocityWithin I c S 0) (t • alongCurveWithin (∇) c J S 0)) := by
  have hc := hJ.isGeodesicCurveOn
  obtain ⟨hmem, hexp⟩ := geodesic_exp hS h0 hc ht
  rcases eq_or_ne t 0 with rfl | hne
  · rw [hJ0, dexp_zero _ _ (zero_smul ℝ _)]
    exact mk_zero hexp.symm
  obtain ⟨γ, K, hK, hKv, hKd⟩ := exp_family (c 0) (curveVelocityWithin I c S 0)
    (alongCurveWithin (∇) c J S 0) hne hmem
  have hsub : uIcc 0 t ⊆ S := hS.ordConnected.uIcc_subset h0 ht
  have h0T : (0 : ℝ) ∈ uIcc 0 t := left_mem_uIcc
  have he : EqOn c γ (uIcc 0 t) := fun r hr ↦
    (geodesic_exp hS h0 hc (hsub hr)).2.symm.trans (congrArg TotalSpace.proj (hKv r hr)).symm
  obtain ⟨K', hK'⟩ := move_field he K
  have h := unique isPreconnected_uIcc (hc.mono hK.uniqueDiffOn hsub) h0T
    (hJ.mono hK.uniqueDiffOn hsub) (hK.congr_totalSpace hK') (by
      refine mk_inj ?_
      rw [hK' 0 h0T, hKv 0 h0T, hJ0, dexp_zero _ _ (zero_smul ℝ _)]
      exact mk_zero (by simp)) (by
      refine mk_inj ?_
      rw [move_deriv hK' h0T, hKd, hJ.alongCurveWithin_subset (hK.uniqueDiffOn 0 h0T) hsub h0T])
  have h1T : t ∈ uIcc 0 t := right_mem_uIcc
  rw [h h1T, hK' t h1T, hKv t h1T]

/-- `d(exp_p)_{tv}` is not invertible exactly if a nonzero Jacobi field vanishes at `0` and `t`. -/
theorem conjugate {c : ℝ → M} {S : Set ℝ} (hS : IsPreconnected S) (h0 : (0 : ℝ) ∈ S)
    (hc : IsGeodesicCurveOn I c S) {t : ℝ} (ht : t ∈ S) (hne : t ≠ 0) :
    ¬ (mfderiv 𝓘(ℝ, TangentSpace I (c 0)) I (riemannianExp I M (c 0))
        (t • curveVelocityWithin I c S 0)).IsInvertible ↔
      ∃ J : ∀ t, TangentSpace I (c t), IsJacobiFieldOn I c J S ∧ (∃ r ∈ S, J r ≠ 0) ∧
        J 0 = 0 ∧ J t = 0 := by
  set D := mfderiv 𝓘(ℝ, TangentSpace I (c 0)) I (riemannianExp I M (c 0))
    (t • curveVelocityWithin I c S 0) with hD
  have hexp := (geodesic_exp hS h0 hc ht).2
  constructor
  · intro hinv
    -- the derivative sends some `w ≠ 0` to `0`
    obtain ⟨w, hw, hDw⟩ : ∃ w : TangentSpace I (c 0), w ≠ 0 ∧ D w = 0 := by
      by_contra! hno
      let D' : E →L[ℝ] E := D
      have hinj : Injective D' :=
        (injective_iff_map_eq_zero _).2 fun w hw ↦ by_contra fun hw0 ↦ hno w hw0 hw
      exact hinv ⟨(LinearEquiv.ofInjectiveEndo (D' : E →ₗ[ℝ] E)
        hinj).toContinuousLinearEquiv, by ext x; rfl⟩
    obtain ⟨J, hJ, hJ0, hJ1⟩ := existence hS hc h0 0 w
    refine ⟨J, hJ, ?_, hJ0, ?_⟩
    · by_contra! hall
      apply hw
      rw [← hJ1, alongCurveWithin_congr _ _ _ (W := fun r ↦ (0 : TangentSpace I (c r)))
        (mem_of_superset self_mem_nhdsWithin hall) (hall 0 h0), alongCurveWithin_zero]
    · refine mk_inj ?_
      have h2 : D (t • w) = 0 := (D.map_smul t w).trans (by rw [hDw, smul_zero])
      rw [exp_formula hS h0 hJ hJ0 ht, hJ1]
      exact (congrArg _ h2).trans (mk_zero hexp)
  · rintro ⟨J, hJ, ⟨r, hr, hJr⟩, hJ0, hJt⟩ hinv
    have hw : alongCurveWithin (∇) c J S 0 ≠ 0 := fun h ↦ hJr
      (unique hS hc h0 hJ (isJacobiFieldOn_zero hc) hJ0 (by rw [h, alongCurveWithin_zero]) hr)
    have hval := exp_formula hS h0 hJ hJ0 ht
    rw [hJt, ← mk_zero hexp] at hval
    obtain ⟨e, he⟩ := hinv
    have h2 : D (t • alongCurveWithin (∇) c J S 0) = 0 := (mk_inj hval).symm
    rw [← he] at h2
    exact smul_ne_zero hne hw (e.map_eq_zero_iff.1 h2)

/-- **geo.riemannian.jacobi.proof.** Let `c` be a geodesic on an interval `S` that contains `0`.
(a) The initial data `J(0) = a`, `J'(0) = b` determine exactly one Jacobi field, and
perpendicular data give a perpendicular field. (b) The variation field of a smooth family of
geodesics with `f(0, ·) = c` is a Jacobi field. (c) With `v = c'(0)`, the Jacobi field with
`J(0) = 0` and `J'(0) = w` is `d(exp_p)_{tv}(tw)`, and for `t ≠ 0` the derivative of `exp_p` at `tv`
is not invertible exactly if a nonzero Jacobi field vanishes at `0` and at `t`. -/
theorem main {c : ℝ → M} {S : Set ℝ} (hS : IsPreconnected S) (h0 : (0 : ℝ) ∈ S)
    (hc : IsGeodesicCurveOn I c S) :
    (∀ a b : TangentSpace I (c 0),
      (∃ J : ∀ t, TangentSpace I (c t),
        (IsJacobiFieldOn I c J S ∧ J 0 = a ∧ alongCurveWithin (∇) c J S 0 = b) ∧
        ∀ K : ∀ t, TangentSpace I (c t), IsJacobiFieldOn I c K S → K 0 = a →
          alongCurveWithin (∇) c K S 0 = b → EqOn K J S) ∧
      (inner ℝ a (curveVelocityWithin I c S 0) = 0 → inner ℝ b (curveVelocityWithin I c S 0) = 0 →
        ∀ J : ∀ t, TangentSpace I (c t), IsJacobiFieldOn I c J S → J 0 = a →
          alongCurveWithin (∇) c J S 0 = b →
          ∀ t ∈ S, inner ℝ (J t) (curveVelocityWithin I c S t) = 0)) ∧
    (∀ (f : ℝ → ℝ → M) (ε : ℝ), 0 < ε →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ f z.1 z.2) (Ioo (-ε) ε ×ˢ S) →
      (∀ s ∈ Ioo (-ε) ε, IsGeodesicCurveOn I (f s) S) → f 0 = c →
        IsJacobiFieldOn I (f 0) (fun t ↦ curveVelocity I (fun s ↦ f s t) 0) S) ∧
    (∀ t ∈ S, t • curveVelocityWithin I c S 0 ∈ expDomain I M (c 0) ∧
      ∀ w : TangentSpace I (c 0), ∀ J : ∀ t, TangentSpace I (c t), IsJacobiFieldOn I c J S →
        J 0 = 0 → alongCurveWithin (∇) c J S 0 = w →
        TotalSpace.mk' E (c t) (J t) =
          TotalSpace.mk' E (riemannianExp I M (c 0) (t • curveVelocityWithin I c S 0))
            (mfderiv 𝓘(ℝ, TangentSpace I (c 0)) I (riemannianExp I M (c 0))
              (t • curveVelocityWithin I c S 0) (t • w))) ∧
    (∀ t ∈ S, t ≠ 0 →
      (¬ (mfderiv 𝓘(ℝ, TangentSpace I (c 0)) I (riemannianExp I M (c 0))
          (t • curveVelocityWithin I c S 0)).IsInvertible ↔
        ∃ J : ∀ t, TangentSpace I (c t), IsJacobiFieldOn I c J S ∧ (∃ r ∈ S, J r ≠ 0) ∧
          J 0 = 0 ∧ J t = 0)) := by
  refine ⟨fun a b ↦ ⟨?_, ?_⟩, fun f ε hε hf hg _ ↦ family hε hS hf hg, fun t ht ↦ ⟨?_, ?_⟩,
    fun t ht hne ↦ conjugate hS h0 hc ht hne⟩
  · obtain ⟨J, hJ, h1, h2⟩ := existence hS hc h0 a b
    exact ⟨J, ⟨hJ, h1, h2⟩, fun K hK k1 k2 ↦
      unique hS hc h0 hK hJ (k1.trans h1.symm) (k2.trans h2.symm)⟩
  · rintro ha hb J hJ rfl rfl t ht
    exact perpendicular hS h0 hJ ha hb ht
  · exact ((Exponential.geodesic_eq_exp _ _ t).1).1 (geodesic_exp hS h0 hc ht).1
  · rintro w J hJ hJ0 rfl
    exact exp_formula hS h0 hJ hJ0 ht

end Arche.Lessons.Riemannian.Jacobi

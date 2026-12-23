import Arche.Lessons.Coverings.FibreAction
import Arche.Lessons.Riemannian.CartanHadamard
import Arche.Lessons.Riemannian.SecondVariation
import TauCeti.Geometry.Manifold.Riemannian.Covering.Complete
import TauCeti.Geometry.Manifold.Riemannian.Covering.Universal
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature

/-!
# The theorem of Bonnet and Myers

The certificate follows the three steps of the proof: the sum of the index forms of the fields
`sin(πt/ℓ) E_i(t)` along a minimal geodesic bounds its length; a bounded complete manifold is compact
by the theorem of Hopf and Rinow; and the same applies to the universal covering, whose fibre is
therefore finite.
-/

open Bundle CovariantDerivative Filter Function Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace Arche.Lessons.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-! ### An orthonormal frame that contains the velocity -/

section Frame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "∇" => leviCivitaConnection I M

variable (I M) in
/-- `Ric(v) ≥ (n - 1) k |v|²` for all tangent vectors `v`. -/
def RicciBound (k : ℝ) : Prop :=
  ∀ (x : M) (v : TangentSpace I x),
    ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤ (∇).ricciTensor x v v

omit [T2Space M] in
/-- The inner product of two parallel fields along a curve is constant. -/
theorem inner_const {c : ℝ → M} {T : ℝ} (hc : IsGeodesicCurveOn I c (Icc 0 T))
    {A B : ∀ t, TangentSpace I (c t)}
    (hA : ∀ t ∈ Icc 0 T, MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun r ↦ TotalSpace.mk' E (c r) (A r)) (Icc 0 T) t ∧ alongCurveWithin (∇) c A (Icc 0 T) t = 0)
    (hB : ∀ t ∈ Icc 0 T, MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun r ↦ TotalSpace.mk' E (c r) (B r)) (Icc 0 T) t ∧ alongCurveWithin (∇) c B (Icc 0 T) t = 0)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    (inner ℝ (A t) (B t) : ℝ) = inner ℝ (A s) (B s) := by
  have hm := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have hmem := fun t ↦ FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (c t)
  refine (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun t ↦ inner ℝ (A t) (B t)) ?_ ?_ ht hs
  all_goals
    intro r hr
    have h := hm.hasDerivWithinAt_inner_alongCurveWithin (hc.mdifferentiableOn r hr)
      (TauCeti.Manifold.differentiableWithinAt_sectionCoord c _ (hA r hr).1 (hmem r))
      (TauCeti.Manifold.differentiableWithinAt_sectionCoord c _ (hB r hr).1 (hmem r))
    rw [(hA r hr).2, (hB r hr).2, inner_zero_left, inner_zero_right, add_zero] at h
  · exact h.differentiableWithinAt
  · simpa using h.hasFDerivWithinAt.fderivWithin (hc.uniqueDiffOn r hr)

variable [I.Boundaryless]

/-- Parallel fields `P_i` along a geodesic of speed `1` that form an orthonormal basis at each point,
where one of them is `c'`. -/
theorem adapted_frame {c : ℝ → M} (hc : IsGeodesicCurveOn I c univ) {T : ℝ} (hT : 0 < T)
    (h1 : ∀ t ∈ Icc 0 T, ‖curveVelocityWithin I c (Icc 0 T) t‖ = 1) :
    ∃ (i₀ : Fin (Module.finrank ℝ E)) (P : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace I (c t)),
      (∀ i, ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (c t) (P i t)) (Icc 0 T)) ∧
      (∀ i, ∀ t ∈ Icc 0 T, alongCurveWithin (∇) c (P i) (Icc 0 T) t = 0) ∧
      (∀ t ∈ Icc 0 T, ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (c t)),
        ∀ i, b i = P i t) ∧
      ∀ t ∈ Icc 0 T, P i₀ t = curveVelocityWithin I c (Icc 0 T) t := by
  have hcT : IsGeodesicCurveOn I c (Icc 0 T) := hc.mono (uniqueDiffOn_Icc hT) (subset_univ _)
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT.le
  have hmem := fun t ↦ FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (c t)
  have hdim : Module.finrank ℝ (TangentSpace I (c 0)) = Fintype.card (Fin (Module.finrank ℝ E)) := by
    rw [Fintype.card_fin]; exact TauCeti.finrank_tangentSpace (I := I) _
  set e₀ := curveVelocityWithin I c (Icc 0 T) 0 with he₀
  have hne : e₀ ≠ 0 := fun h ↦ by simpa [← he₀, h] using h1 0 h0
  have hpos : 0 < Module.finrank ℝ E := by
    have : Nontrivial (TangentSpace I (c 0)) := ⟨e₀, 0, hne⟩
    have := Module.finrank_pos (R := ℝ) (M := TangentSpace I (c 0))
    rwa [hdim, Fintype.card_fin] at this
  let i₀ : Fin (Module.finrank ℝ E) := ⟨0, hpos⟩
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) hdim
    (v := fun _ ↦ e₀) (s := {i₀}) (by
      refine ⟨fun i ↦ h1 0 h0, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩)
  obtain ⟨P, hP0, hP, hon⟩ := hc.exists_parallel_orthonormalBasis (a := 0) (b := T) (τ := 0)
    (by simp) h0 b
  have hD : ∀ i, ∀ t ∈ Icc 0 T, alongCurveWithin (∇) c (P i) (Icc 0 T) t = 0 := fun i t ht ↦ by
    have hcm : MDifferentiableAt 𝓘(ℝ) I c t :=
      ((contMDiff_proj (TangentSpace I)).contMDiffAt.comp t (hP i t ht).1).mdifferentiableAt (by simp)
    rw [alongCurveWithin_eq_alongCurve _ _ _ (hcT.uniqueDiffOn t ht) hcm
      (TauCeti.Manifold.differentiableAt_sectionCoord c (P i)
        ((hP i t ht).1.mdifferentiableAt (by simp)) (hmem t)), (hP i t ht).2]
  have hPs : ∀ i, ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (c t) (P i t)) (Icc 0 T) :=
    fun i t ht ↦ (hP i t ht).1.contMDiffWithinAt
  refine ⟨i₀, P, hPs, hD, hon, fun t ht ↦ ?_⟩
  obtain ⟨b', hb'⟩ := hon t ht
  -- the coefficients `⟨P_i, c'⟩` are constant
  have hcoef : ∀ i, (inner ℝ (b' i) (curveVelocityWithin I c (Icc 0 T) t) : ℝ) =
      inner ℝ (b' i) (b' i₀) := fun i ↦ by
    rw [hb', inner_const hcT (A := P i) (B := curveVelocityWithin I c (Icc 0 T))
      (fun t ht ↦ ⟨(hPs i t ht).mdifferentiableWithinAt (by simp), hD i t ht⟩)
      (fun t ht ↦ ⟨(hcT.contMDiffOn_curveVelocityLiftWithin_infty t ht).mdifferentiableWithinAt
        (by simp), hcT.accelerationWithin_eq_zero t ht⟩) h0 ht, hP0, ← he₀,
      ← hb i₀ (mem_singleton _), b.inner_eq_ite, ← hb', b'.inner_eq_ite]
  rw [← hb' i₀]
  exact (InnerProductSpace.ext_inner_left_basis b'.toBasis fun i ↦ by simpa using hcoef i).symm

end Frame

/-! ### Step 1: the distance -/

section Distance

variable [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

local notation "∇" => leviCivitaConnection I M

/-- A geodesic of speed `1` from `p` to `q` of the length `d(p, q)`, defined on `ℝ`. -/
theorem minimal {p q : M} (hp : expDomain I M p = univ) (hpq : p ≠ q) :
    ∃ c : ℝ → M, IsGeodesicCurveOn I c univ ∧ c 0 = p ∧ c (dist p q) = q ∧
      (∀ t ∈ Icc 0 (dist p q), ‖curveVelocityWithin I c (Icc 0 (dist p q)) t‖ = 1) ∧
      pathELength I c 0 (dist p q) = edist p q := by
  have hℓ := dist_pos.2 hpq
  obtain ⟨v, hv, hvn⟩ := HopfRinow.joined hp q
  let u : TangentSpace I p := (dist p q)⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, hvn, norm_inv, Real.norm_of_nonneg hℓ.le, inv_mul_cancel₀ hℓ.ne']
  have hJ : geodesicInterval I M p u = univ := eq_univ_of_forall fun t ↦
    (Exponential.geodesic_eq_exp p u t).1.2 (hp ▸ mem_univ _)
  have hg : IsGeodesicCurveOn I (maximalGeodesic I M p u) univ :=
    hJ ▸ (Exponential.maximal_isGeodesic p u).isGeodesicCurveOn
  refine ⟨maximalGeodesic I M p u, hg, maximalGeodesic_zero p u, ?_, fun t ht ↦ ?_, ?_⟩
  · rw [(Exponential.geodesic_eq_exp p u _).2 (hJ ▸ mem_univ _), smul_inv_smul₀ hℓ.ne', hv]
  · rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hℓ t ht)
      (hg.mdifferentiableOn t (mem_univ t)), ← hJ,
      norm_curveVelocityWithin_maximalGeodesic (hJ ▸ mem_univ t), hu]
  · rw [pathELength_maximalGeodesic (hJ ▸ mem_univ _) (hJ ▸ mem_univ _), ← ofReal_norm, hu,
      ENNReal.ofReal_one, one_mul, sub_zero, edist_dist]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- The integrand of `I(V_i, V_i)` for `V_i = φ E_i` with a parallel unit field `E_i`. -/
theorem integrand_smul {c : ℝ → M} {ℓ : ℝ} (hc : IsGeodesicCurveOn I c (Icc 0 ℓ))
    {P : ∀ t, TangentSpace I (c t)}
    (hP : ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (c t) (P t)) (Icc 0 ℓ))
    (hD : ∀ t ∈ Icc 0 ℓ, alongCurveWithin (∇) c P (Icc 0 ℓ) t = 0) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t, HasDerivAt φ (φ' t) t) {t : ℝ} (ht : t ∈ Icc 0 ℓ) (h1 : ‖P t‖ = 1) :
    SecondVariation.integrand I c ℓ (fun t ↦ φ t • P t) (fun t ↦ φ t • P t) t =
      φ' t ^ 2 - φ t ^ 2 * inner ℝ (P t) ((∇).curvatureTensor (c t) (P t)
        (curveVelocityWithin I c (Icc 0 ℓ) t) (curveVelocityWithin I c (Icc 0 ℓ) t)) := by
  have hmem := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (c t)
  have h : alongCurveWithin (∇) c (fun t ↦ φ t • P t) (Icc 0 ℓ) t = φ' t • P t := by
    rw [alongCurveWithin_smul _ c P _ _ (hφ t).differentiableAt.differentiableWithinAt
      (TauCeti.Manifold.differentiableWithinAt_sectionCoord c P
        ((hP t ht).mdifferentiableWithinAt (by simp)) hmem), hD t ht, smul_zero, add_zero,
      (hφ t).hasDerivWithinAt.derivWithin (hc.uniqueDiffOn t ht)]
  rw [SecondVariation.integrand, h]
  simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, h1, mul_one, Real.norm_eq_abs, sq_abs]
  rw [real_inner_comm]
  ring

/-- `∫ sin²(πt/ℓ) = ∫ cos²(πt/ℓ) = ℓ/2` on `[0, ℓ]`. -/
theorem integrals {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫ t in (0 : ℝ)..ℓ, Real.sin (Real.pi / ℓ * t) ^ 2 = ℓ / 2 ∧
    ∫ t in (0 : ℝ)..ℓ, Real.cos (Real.pi / ℓ * t) ^ 2 = ℓ / 2 := by
  have h : Real.pi / ℓ ≠ 0 := (div_pos Real.pi_pos hℓ).ne'
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.sin x ^ 2) h, integral_sin_sq,
      div_mul_cancel₀ _ hℓ.ne']
    simp
    field_simp
  · rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x ^ 2) h, integral_cos_sq,
      div_mul_cancel₀ _ hℓ.ne']
    simp
    field_simp

/-- **Step 1**: the distance of two points is at most `π / √k`. -/
theorem dist_le (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k) (hR : RicciBound I M k) {p : M}
    (hp : expDomain I M p = univ) (q : M) : dist p q ≤ Real.pi / √k := by
  rcases eq_or_ne p q with rfl | hpq
  · rw [dist_self]; positivity
  have hℓ := dist_pos.2 hpq
  obtain ⟨c, hcu, hc0, hcℓ, h1, hlen⟩ := minimal (I := I) hp hpq
  set ℓ := dist p q
  have hc : IsGeodesicCurveOn I c (Icc 0 ℓ) := hcu.mono (uniqueDiffOn_Icc hℓ) (subset_univ _)
  obtain ⟨i₀, P, hPs, hD, hon, hi₀⟩ := adapted_frame hcu hℓ h1
  let φ : ℝ → ℝ := fun t ↦ Real.sin (Real.pi / ℓ * t)
  let φ' : ℝ → ℝ := fun t ↦ Real.pi / ℓ * Real.cos (Real.pi / ℓ * t)
  have hφ : ∀ t, HasDerivAt φ (φ' t) t := fun t ↦ by
    simpa [φ, φ', mul_comm] using ((hasDerivAt_id t).const_mul (Real.pi / ℓ)).sin
  have hφs : ContDiff ℝ ∞ φ := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  let V : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace I (c t) := fun i t ↦ φ t • P i t
  have hVs : ∀ i, ContMDiffOn 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (c t) (V i t)) (Icc 0 ℓ) :=
    fun i ↦ ContMDiffOn.smul_totalSpace (contMDiff_iff_contDiff.2 hφs).contMDiffOn (hPs i)
  -- (c) of the second variation: every `I(V_i, V_i)` with `E_i ⟂ c'` is `≥ 0`
  have hindex : ∀ i ∈ Finset.univ.erase i₀, 0 ≤ SecondVariation.index I c ℓ (V i) (V i) := by
    intro i hi
    refine (SecondVariation.main hℓ hc h1).2 (by rw [hc0, hcℓ]; exact hlen) (V i) (hVs i)
      (fun t ht ↦ ?_) (by simp [V, φ]) ?_
    · obtain ⟨b, hb⟩ := hon t ht
      rw [← hi₀ t ht, real_inner_smul_left, ← hb, ← hb, b.inner_eq_ite,
        ite_eq_right (Finset.ne_of_mem_erase hi), mul_zero]
    · simp [V, φ, div_mul_cancel₀ _ hℓ.ne']
  -- the sum of the integrands contains only the Ricci curvature
  have hsum : ∀ t ∈ Icc 0 ℓ, ∑ i ∈ Finset.univ.erase i₀, SecondVariation.integrand I c ℓ (V i) (V i) t =
      ((Module.finrank ℝ E : ℝ) - 1) * φ' t ^ 2 - φ t ^ 2 * (∇).ricciTensor (c t)
        (curveVelocityWithin I c (Icc 0 ℓ) t) (curveVelocityWithin I c (Icc 0 ℓ) t) := by
    intro t ht
    obtain ⟨b, hb⟩ := hon t ht
    have hterm := fun i ↦ integrand_smul hc (hPs i) (hD i) hφ ht (by rw [← hb]; exact b.norm_eq_one i)
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by lia), Nat.cast_one, ← Finset.mul_sum, (∇).ricciTensor_eq_sum_inner _ b,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    simp only [hb]
    rw [hi₀ t ht, CovariantDerivative.curvatureTensor_self]
    simp
  -- integrate
  have hint : ∀ i, IntervalIntegrable (SecondVariation.integrand I c ℓ (V i) (V i))
      MeasureTheory.volume 0 ℓ := fun i ↦
    ((SecondVariation.integrand_continuous hc (hVs i)).mono
      (uIcc_of_le hℓ.le).le).intervalIntegrable
  have hints : IntervalIntegrable (fun t ↦ ∑ i ∈ Finset.univ.erase i₀,
      SecondVariation.integrand I c ℓ (V i) (V i) t) MeasureTheory.volume 0 ℓ := by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (Finset.univ.erase i₀) fun i _ ↦ hint i
  have hle : 0 ≤ ∫ t in (0 : ℝ)..ℓ, ((Module.finrank ℝ E : ℝ) - 1) *
      ((Real.pi / ℓ) ^ 2 * Real.cos (Real.pi / ℓ * t) ^ 2 - k * Real.sin (Real.pi / ℓ * t) ^ 2) := by
    refine (Finset.sum_nonneg hindex).trans ?_
    simp only [SecondVariation.index]
    rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint i]
    refine intervalIntegral.integral_mono_on hℓ.le hints
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
    rw [hsum t ht]
    have h := hR (c t) (curveVelocityWithin I c (Icc 0 ℓ) t)
    rw [h1 t ht, one_pow, mul_one] at h
    have := mul_le_mul_of_nonneg_left h (sq_nonneg (φ t))
    simp only [φ, φ'] at this ⊢
    linarith
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, (integrals hℓ).1,
    (integrals hℓ).2] at hle
  have hn' : (0 : ℝ) < (Module.finrank ℝ E : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
    linarith
  have h2 : k ≤ (Real.pi / ℓ) ^ 2 := by
    have := nonneg_of_mul_nonneg_right hle hn'
    nlinarith
  rw [le_div_iff₀ (Real.sqrt_pos.2 hk), ← le_div_iff₀' hℓ]
  exact Real.sqrt_le_iff.2 ⟨by positivity, h2⟩

/-- **Step 2**: `M` is bounded, closed in itself and complete, so it is compact. -/
theorem compact [Nonempty M] [CompleteSpace M] (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hR : RicciBound I M k) : CompactSpace M := by
  have h14 := (HopfRinow.main (I := I) (M := M)).1.out 1 4
  have h12 := (HopfRinow.main (I := I) (M := M)).1.out 1 2
  refine ⟨h14.1 ‹_› univ isClosed_univ (Metric.isBounded_iff.2 ⟨Real.pi / √k, fun p _ q _ ↦ ?_⟩)⟩
  exact dist_le hn hk hR (HopfRinow.exp_of_extend (h12.1 ‹_›) p) q

end Distance

/-! ### Step 3: the universal covering -/

section Covering

variable [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [T2Space X]
  [IsManifold I ∞ X] [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)] {ϖ : X → M}

/-- A covering that is a local isometry has complete total space: a geodesic of `M` exists on `ℝ`,
and its lifts are the geodesics of the covering. -/
theorem lift_complete (hϖ : IsLocalRiemannianIsometry I I ϖ) (hc : IsCoveringMap ϖ)
    (hM : ∀ y : M, expDomain I M y = univ) (x : X) : expDomain I X x = univ := by
  refine eq_univ_of_forall fun v ↦ ?_
  have hJ : geodesicInterval I M (ϖ x) (mfderiv I I ϖ x v) = univ := eq_univ_of_forall fun t ↦
    (Exponential.geodesic_eq_exp _ _ t).1.2 (hM _ ▸ mem_univ _)
  obtain ⟨Γ, hΓ, -⟩ := hϖ.exists_isGeodesicCurveOnFrom_univ_of_isCoveringMap hc
    (hJ ▸ Exponential.maximal_isGeodesic (ϖ x) (mfderiv I I ϖ x v))
  have h := (Jacobi.geodesic_exp isPreconnected_univ (mem_univ (0 : ℝ)) hΓ.isGeodesicCurveOn
    (mem_univ (1 : ℝ))).1
  exact CartanHadamard.mem_move hΓ.initial_eq h

omit [I.Boundaryless] in
/-- The Ricci curvature is the same at `x` and `ϖ(x)`. -/
theorem lift_ricci (hϖ : IsLocalRiemannianIsometry I I ϖ) {k : ℝ} (hR : RicciBound I M k) :
    RicciBound I X k := fun x v ↦ by
  have h := hR (ϖ x) (mfderiv I I ϖ x v)
  rwa [hϖ.ricciTensor_mfderiv, hϖ.norm_mfderiv] at h

/-- Step 2 for a manifold whose distance is the one of its inner products. -/
theorem compact_of_ricci [Nonempty X] [PreconnectedSpace X] (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ}
    (hk : 0 < k) (hR : RicciBound I X k) (hX : ∀ x : X, expDomain I X x = univ) :
    CompactSpace X := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) I
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : X ↦ TangentSpace I x)
  let : MetricSpace X := MetricSpace.ofRiemannianMetric I X
  have h13 := (HopfRinow.main (I := I) (M := X)).1.out 1 3
  have : CompleteSpace X := h13.2 ⟨Classical.arbitrary X, hX _⟩
  exact compact (I := I) hn hk hR

omit [T2Space X] in
/-- A fibre of a covering with compact total space is closed and discrete, so it is finite. -/
theorem fibre_finite [CompactSpace X] (hc : IsCoveringMap ϖ) (y : M) : Finite (ϖ ⁻¹' {y}) := by
  have h1 : CompactSpace (ϖ ⁻¹' {y}) :=
    isCompact_iff_compactSpace.1 ((isClosed_singleton.preimage hc.continuous).isCompact)
  have h2 : DiscreteTopology (ϖ ⁻¹' {y}) := (hc y).discreteTopology_fiber
  exact finite_of_compact_of_discrete

/-- **Step 3**: the fundamental group is finite. -/
theorem finite_group [PathConnectedSpace M] (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ}
    (hk : 0 < k) (hR : RicciBound I M k) (hM : ∀ x : M, expDomain I M x = univ) (p : M) :
    Finite (FundamentalGroup M p) := by
  have := I.locallyPathConnectedSpace_of_chartedSpace M
  have := I.semilocallySimplyConnectedSpace M
  open scoped TauCeti in
  have hϖ := UniversalCover.isLocalRiemannianIsometry_proj (I := I) p
  have hc := UniversalCover.isCoveringMap p
  open scoped TauCeti in
  have : CompactSpace (UniversalCover p) :=
    compact_of_ricci (I := I) hn hk (lift_ricci hϖ hR) (lift_complete hϖ hc hM)
  obtain ⟨x, hx⟩ : ∃ x : UniversalCover p, UniversalCover.proj x = p :=
    ⟨UniversalCover.basepointLift p, UniversalCover.proj_basepointLift p⟩
  have hf := fibre_finite hc (UniversalCover.proj x)
  obtain ⟨e⟩ := (Coverings.FibreAction.cosets hc x).1
  have hbot : (FundamentalGroup.map (Coverings.FibreAction.proj hc) x).range = ⊥ :=
    (Subgroup.eq_bot_iff_forall _).2 fun g ⟨a, ha⟩ ↦ by
      rw [← ha, Subsingleton.elim a 1, map_one]
  rw [hbot] at e
  rw [← hx]
  exact Finite.of_equiv _ (e.trans (QuotientGroup.quotientBot.toEquiv))

end Covering

/-- **The theorem of Bonnet and Myers** (`geo.riemannian.bonnet-myers.proof`): on a complete connected
Riemannian manifold of dimension `n ≥ 2` with `Ric(v) ≥ (n - 1) k |v|²`, `k > 0`, two points have a
distance at most `π / √k`; the manifold is compact and its fundamental group is finite. -/
theorem main [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    [ConnectedSpace M] [CompleteSpace M] (hn : 2 ≤ Module.finrank ℝ E) {k : ℝ} (hk : 0 < k)
    (hR : ∀ (x : M) (v : TangentSpace I x),
      ((Module.finrank ℝ E : ℝ) - 1) * k * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v) :
    (∀ p q : M, dist p q ≤ Real.pi / √k) ∧ CompactSpace M ∧ ∀ p : M, Finite (FundamentalGroup M p) := by
  have h12 := (HopfRinow.main (I := I) (M := M)).1.out 1 2
  have hM : ∀ p : M, expDomain I M p = univ := HopfRinow.exp_of_extend (h12.1 ‹_›)
  have := I.pathConnectedSpace M
  exact ⟨fun p q ↦ dist_le hn hk hR (hM p) q, compact (I := I) hn hk hR,
    finite_group (I := I) hn hk hR hM⟩

end Arche.Lessons.Riemannian.BonnetMyers

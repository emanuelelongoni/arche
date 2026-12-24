import Arche.Lessons.Riemannian.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.VariationField
import TauCeti.Geometry.Manifold.PiecewisePath

/-!
# Short geodesics are the shortest curves

The certificate follows the five steps of the proof. A curve is a piecewise `C¹` curve
(`IsPiecewiseContMDiffOn I 1`), its length is Mathlib's `pathELength`, and
`IsNormalDomain I M p (ball 0 ε)` says that `exp_p` is defined on the ball of the radius `ε`, is
injective there and is a local diffeomorphism, so that it is a diffeomorphism onto the open set
`U = exp_p (ball 0 ε)`. Its inverse is `riemannianLog I M p (ball 0 ε)`.
-/

open Bundle CovariantDerivative Filter Function Manifold Set TauCeti TauCeti.Manifold MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace Arche.Lessons.Riemannian.Geodesics

section Topological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-! ### Step 1: the lemma of Gauss -/

/-- `∂_t⟨S, T⟩ = ⟨D_t S, T⟩ = ⟨D_s T, T⟩ = ½ ∂_s |v + s w|² = ⟨v, w⟩` for `s = 0`. -/
theorem gauss_deriv {p : M} {v w : TangentSpace I p} {f : ℝ → ℝ → M}
    (hf : ∀ s t : ℝ, f s t = riemannianExp I M p (t • (v + s • w))) {t : ℝ}
    (ht : t ∈ geodesicInterval I M p v) :
    HasDerivAt (fun t ↦ inner ℝ (variationField I f t) (curveVelocity I (f 0) t))
      (inner ℝ v w) t := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have hsm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ f z.1 z.2) (0, t) :=
    (contMDiffAt_radialVariation hf (u := 0) (t := t)
      (by simpa using ((Exponential.geodesic_eq_exp p v t).1).1 ht)).of_le (by simp)
  -- the product rule, with `D_t T = 0`
  have h1 := hasDerivAt_inner_variationField_curveVelocity hsm
  rw [acceleration_radialVariation_eq_zero hf (u := 0) (by simpa using ht), inner_zero_right,
    add_zero] at h1
  -- the rule for mixed derivatives: `2⟨D_t S, T⟩ = ∂_s |T|²`
  have h2 := hasDerivAt_norm_sq_curveVelocity hsm
  -- `|T| = |v + s w|`, as the curves are geodesics
  have h3 : (fun s ↦ ‖curveVelocity I (f s) t‖ ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ ‖v + s • w‖ ^ 2 := by
    filter_upwards [eventually_mem_geodesicInterval_add_smul (w := w) ht] with s hs
    have h := inner_curveVelocity_maximalGeodesic_self hs
    rw [← radialVariation_eq_maximalGeodesic hf s] at h
    simpa only [real_inner_self_eq_norm_sq] using h
  have h4 : HasDerivAt (fun s : ℝ ↦ ‖v + s • w‖ ^ 2) (2 * inner ℝ v w) 0 := by
    have h : HasDerivAt (fun s : ℝ ↦ v + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    simpa using h.norm_sq
  have h5 := (h2.congr_of_eventuallyEq h3.symm).unique h4
  exact h1.congr_deriv (mul_left_cancel₀ two_ne_zero h5)

/-- Part (a). `⟨S, T⟩` is `0` for `t = 0` and has the derivative `⟨v, w⟩`; for `t = 1` it is
`⟨d(exp_p)_v w, d(exp_p)_v v⟩`. -/
theorem gauss {p : M} {v : TangentSpace I p} (hv : v ∈ expDomain I M p) (w : TangentSpace I p) :
    inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v)
      (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) = inner ℝ v w := by
  let f : ℝ → ℝ → M := fun s t ↦ riemannianExp I M p (t • (v + s • w))
  have hf : ∀ s t : ℝ, f s t = riemannianExp I M p (t • (v + s • w)) := fun _ _ ↦ rfl
  have h1mem : (1 : ℝ) ∈ geodesicInterval I M p v :=
    (Exponential.geodesic_eq_exp p v 1).1.2 (by rwa [one_smul])
  have hmem : ∀ t ∈ uIcc (0 : ℝ) 1, t ∈ geodesicInterval I M p v := fun t ht ↦
    ordConnected_geodesicInterval.uIcc_subset zero_mem_geodesicInterval h1mem ht
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ gauss_deriv hf (hmem t ht)) intervalIntegrable_const
  have hS (t : ℝ) (ht : t ∈ geodesicInterval I M p v) := variationField_radialVariation hf ht
  have h0 : inner ℝ (variationField I f 0) (curveVelocity I (f 0) 0) = 0 := by
    have h : variationField I f 0 = 0 := (hS 0 zero_mem_geodesicInterval).trans
      ((congrArg (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((0 : ℝ) • v))
        (zero_smul ℝ w)).trans (map_zero _))
    rw [h, inner_zero_left]
  have hT : curveVelocity I (f 0) 1 =
      mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) ((1 : ℝ) • v) v := by
    have h : f 0 = fun t : ℝ ↦ riemannianExp I M p (t • v) := radialVariation_zero hf
    rw [h]
    exact curveVelocity_riemannianExp_smul (by rwa [one_smul])
  rw [h0, sub_zero, intervalIntegral.integral_const, sub_zero, one_smul, hS 1 h1mem, hT] at hint
  rw [hint, real_inner_comm]
  have key : ∀ x y : TangentSpace I p, x = v → y = v →
      @inner ℝ (TangentSpace I (riemannianExp I M p y)) _
        (show TangentSpace I (riemannianExp I M p y) from
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x ((1 : ℝ) • w))
        (show TangentSpace I (riemannianExp I M p y) from
          mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) x v) =
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v) := by
    rintro x y rfl rfl
    rw [one_smul]
  exact (key _ ((1 : ℝ) • (v + (0 : ℝ) • w)) (one_smul ℝ v) (by simp)).symm

/-! ### Step 2: the radial function -/

variable {p : M} {U : Set (TangentSpace I p)}

/-- For `q = exp_p v ≠ p` let `N = d(exp_p)_v (v/|v|)`. Then `|N| = 1`, and the derivative of `|v|` in
the direction `w`, with `u = d(exp_p)_v w`, is `⟨v, w⟩/|v| = ⟨u, N⟩`. -/
theorem radial (h : IsNormalDomain I M p U) {q : M} (hq : q ∈ riemannianExp I M p '' U)
    (hne : q ≠ p) : ∃ N : TangentSpace I q, ‖N‖ = 1 ∧
      mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) q N =
        ‖riemannianLog I M p U q‖⁻¹ • riemannianLog I M p U q ∧
      ∀ u : TangentSpace I q, inner ℝ (riemannianLog I M p U q)
          (mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) q u) /
        ‖riemannianLog I M p U q‖ = inner ℝ u N := by
  obtain ⟨v, hv, rfl⟩ := hq
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hne (riemannianExp_zero p)
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
  let A : TangentSpace I p →L[ℝ] TangentSpace I (riemannianExp I M p v) :=
    mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v
  let B : TangentSpace I (riemannianExp I M p v) →L[ℝ] TangentSpace I p :=
    mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) (riemannianExp I M p v)
  have hBA : ∀ w, B (A w) = w := fun w ↦
    DFunLike.congr_fun (h.mfderiv_riemannianLog_comp_mfderiv_riemannianExp hv) w
  have hAB : ∀ u, A (B u) = u := fun u ↦
    DFunLike.congr_fun (h.mfderiv_riemannianExp_comp_mfderiv_riemannianLog hv) u
  have hG : ∀ w, inner ℝ (A v) (A w) = inner ℝ v w := gauss (h.subset_expDomain hv)
  have hAv : ‖A v‖ = ‖v‖ := by
    have := hG v
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  refine ⟨A (‖v‖⁻¹ • v), ?_, ?_, fun u ↦ ?_⟩
  · rw [map_smul, norm_smul, hAv, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [h.riemannianLog_riemannianExp hv]
    exact hBA _
  · rw [h.riemannianLog_riemannianExp hv]
    change inner ℝ v (B u) / ‖v‖ = _
    rw [map_smul, inner_smul_right, ← hG (B u), hAB, real_inner_comm, div_eq_inv_mul]

/-- The function `r` along a curve: `(r ∘ c)' ≤ |c'|`, and equality holds only if `c'` is a multiple
`≥ 0` of `N`; then `w = exp_p⁻¹ ∘ c` has the derivative `|c'| w/|w|`. -/
theorem radial_curve (h : IsNormalDomain I M p U) {c : ℝ → M} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c t) (hq : c t ∈ riemannianExp I M p '' U) (hne : c t ≠ p) :
    ∃ (w' : TangentSpace I p) (r' : ℝ), HasDerivAt (fun s ↦ riemannianLog I M p U (c s)) w' t ∧
      HasDerivAt (fun s ↦ ‖riemannianLog I M p U (c s)‖) r' t ∧ r' ≤ ‖curveVelocity I c t‖ ∧
      (r' = ‖curveVelocity I c t‖ →
        w' = (r' * ‖riemannianLog I M p U (c t)‖⁻¹) • riemannianLog I M p U (c t)) := by
  obtain ⟨N, hN, hBN, hr⟩ := radial h hq hne
  let B : TangentSpace I (c t) →L[ℝ] TangentSpace I p :=
    mfderiv I 𝓘(ℝ, TangentSpace I p) (riemannianLog I M p U) (c t)
  have hw : HasDerivAt (fun s ↦ riemannianLog I M p U (c s)) (B (curveVelocity I c t)) t := by
    have h1 := (h.mdifferentiableAt_riemannianLog hq).hasMFDerivAt.comp t hc.hasMFDerivAt
    have h2 : HasFDerivAt (fun s ↦ riemannianLog I M p U (c s))
      (B.comp (mfderiv 𝓘(ℝ, ℝ) I c t : ℝ →L[ℝ] TangentSpace I (c t))) t := h1.hasFDerivAt
    exact h2.hasDerivAt.congr_deriv (congrArg B (curveVelocity_apply (I := I)).symm)
  have hw0 : riemannianLog I M p U (c t) ≠ 0 := by
    intro h0
    apply hne
    rw [← riemannianExp_riemannianLog hq, h0, riemannianExp_zero]
  refine ⟨_, inner ℝ (curveVelocity I c t) N, hw, ?_, ?_, fun heq ↦ ?_⟩
  · have h2 := (hw.norm_sq).sqrt (by simpa using hw0)
    have h3 : (fun s ↦ √(‖riemannianLog I M p U (c s)‖ ^ 2)) =
        fun s ↦ ‖riemannianLog I M p U (c s)‖ := funext fun s ↦ Real.sqrt_sq (norm_nonneg _)
    rw [h3] at h2
    refine h2.congr_deriv ?_
    rw [← hr, Real.sqrt_sq (norm_nonneg _)]
    exact mul_div_mul_left _ _ two_ne_zero
  · simpa [hN] using real_inner_le_norm (curveVelocity I c t) N
  · have h4 : inner ℝ (curveVelocity I c t) N = ‖curveVelocity I c t‖ * ‖N‖ := by
      rw [heq, hN, mul_one]
    have h5 := inner_eq_norm_mul_iff_real.1 h4
    rw [hN, one_smul, ← heq] at h5
    rw [mul_smul, ← hBN]
    exact (congrArg B h5).trans (map_smul B _ N)

/-! ### Step 3: curves from the centre -/

variable {c : ℝ → M} {a b : ℝ}

omit [I.Boundaryless] [T2Space M] in
theorem continuousOn_radius (h : IsNormalDomain I M p U) {S : Set ℝ} (hc : ContinuousOn c S)
    (hU : MapsTo c S (riemannianExp I M p '' U)) :
    ContinuousOn (fun t ↦ riemannianLog I M p U (c t)) S :=
  h.continuousOn_riemannianLog.comp hc hU

/-- For a `C¹` piece in `U`: from the last time `a₀` with `c(a₀) = p` on, `∫ |c'| ≥ ∫ (r ∘ c)'`. -/
theorem piece_le (h : IsNormalDomain I M p U) {s t : ℝ} (hst : s < t)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c (Icc s t)) (hU : MapsTo c (Icc s t) (riemannianExp I M p '' U)) :
    ENNReal.ofReal (‖riemannianLog I M p U (c t)‖ - ‖riemannianLog I M p U (c s)‖) ≤
      pathELength I c s t := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨a₀, ha₀, hr₀, hlast⟩ : ∃ a₀ ∈ Icc s t, ‖riemannianLog I M p U (c a₀)‖ ≤
      ‖riemannianLog I M p U (c s)‖ ∧ ∀ τ ∈ Ioo a₀ t, c τ ≠ p := by
    rcases (Icc s t ∩ c ⁻¹' {p}).eq_empty_or_nonempty with hA | hA
    · exact ⟨s, left_mem_Icc.2 hst.le, le_rfl, fun τ hτ hp ↦
        hA.subset (show τ ∈ Icc s t ∩ c ⁻¹' {p} from ⟨Ioo_subset_Icc_self hτ, hp⟩)⟩
    · have hcomp : IsCompact (Icc s t ∩ c ⁻¹' {p}) := isCompact_Icc.of_isClosed_subset
        (hc.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        inter_subset_left
      obtain ⟨a₀, ⟨h1, h2⟩, h3⟩ := hcomp.exists_isGreatest hA
      refine ⟨a₀, h1, ?_, fun τ hτ hp ↦ hτ.1.not_ge (h3 ⟨⟨h1.1.trans hτ.1.le, hτ.2.le⟩, hp⟩)⟩
      rw [show c a₀ = p from h2, h.riemannianLog_self, norm_zero]
      exact norm_nonneg _
  have hsub : Icc a₀ t ⊆ Icc s t := Icc_subset_Icc_left ha₀.1
  have hσ := (hc.continuousOn_norm_curveVelocityWithin (uniqueDiffOn_Icc hst).uniqueMDiffOn)
  have key : ‖riemannianLog I M p U (c t)‖ - ‖riemannianLog I M p U (c a₀)‖ ≤
      ∫ τ in a₀..t, ‖curveVelocityWithin I c (Icc s t) τ‖ := by
    have hd : ∀ τ ∈ Ioo a₀ t, ∃ r' : ℝ, HasDerivAt (fun τ ↦ ‖riemannianLog I M p U (c τ)‖) r' τ ∧
        r' ≤ ‖curveVelocityWithin I c (Icc s t) τ‖ := by
      intro τ hτ
      have hN : Icc s t ∈ 𝓝 τ := Icc_mem_nhds (ha₀.1.trans_lt hτ.1) hτ.2
      have hτ' := hsub (Ioo_subset_Icc_self hτ)
      obtain ⟨-, r', -, h2, h3, -⟩ := radial_curve h
        (((hc τ hτ').contMDiffAt hN).mdifferentiableAt one_ne_zero) (hU hτ') (hlast τ hτ)
      exact ⟨r', h2, by rwa [curveVelocityWithin_of_mem_nhds hN]⟩
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ha₀.2
      (g' := deriv fun τ ↦ ‖riemannianLog I M p U (c τ)‖)
      ((continuousOn_radius h hc.continuousOn hU).norm.mono hsub) (fun τ hτ ↦ ?_)
      ((hσ.mono hsub).integrableOn_compact isCompact_Icc) (fun τ hτ ↦ ?_)
    · obtain ⟨r', h1, -⟩ := hd τ hτ
      rw [h1.deriv]
      exact h1.hasDerivWithinAt
    · obtain ⟨r', h1, h2⟩ := hd τ hτ
      rwa [h1.deriv]
  calc _ ≤ ENNReal.ofReal (∫ τ in a₀..t, ‖curveVelocityWithin I c (Icc s t) τ‖) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = pathELength I c a₀ t := (hc.pathELength_eq_ofReal_integral_norm_curveVelocityWithin hsub).symm
    _ ≤ _ := pathELength_mono ha₀.1 le_rfl

/-- The same for a curve with corners, by addition over the pieces. -/
theorem radius_le (h : IsNormalDomain I M p U) (hc : IsPiecewiseContMDiffOn I 1 c a b)
    (hU : MapsTo c (Icc a b) (riemannianExp I M p '' U)) {s t : ℝ} (has : a ≤ s) (hst : s ≤ t)
    (htb : t ≤ b) :
    ENNReal.ofReal (‖riemannianLog I M p U (c t)‖ - ‖riemannianLog I M p U (c s)‖) ≤
      pathELength I c s t := by
  rcases hst.eq_or_lt with rfl | hst
  · simp
  refine (hc.mono has hst htb).induction_on
    (P := fun u v ↦ MapsTo c (Icc u v) (riemannianExp I M p '' U) →
      ENNReal.ofReal (‖riemannianLog I M p U (c v)‖ - ‖riemannianLog I M p U (c u)‖) ≤
        pathELength I c u v)
    (fun u v huv hγ hm ↦ piece_le h huv hγ hm) (fun u v w huv hvw h1 h2 hm ↦ ?_)
    (hU.mono_left (Icc_subset_Icc has htb))
  rw [← pathELength_add huv.le hvw.le]
  refine le_trans ?_ (add_le_add (h1 (hm.mono_left (Icc_subset_Icc_right hvw.le)))
    (h2 (hm.mono_left (Icc_subset_Icc_left huv.le))))
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) ENNReal.ofReal_add_le
  ring

/-- A curve that begins at `p` and does not stay in `U = exp_p (ball 0 ε)` has a length of at least
`ε`: for `ϱ < ε` there is a first time at which `c` leaves `exp_p (ball 0 ϱ)`. -/
theorem escape {ε : ℝ} (h : IsNormalDomain I M p (Metric.ball 0 ε))
    (hc : IsPiecewiseContMDiffOn I 1 c a b) (ha : c a = p)
    (hex : ¬ MapsTo c (Icc a b) (riemannianExp I M p '' Metric.ball 0 ε)) :
    ENNReal.ofReal ε ≤ pathELength I c a b := by
  refine le_of_forall_lt fun x hx ↦ ?_
  obtain ⟨ϱ', hϱ', hxϱ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hx
  have hε : 0 < ε := by simpa using h.zero_mem
  obtain ⟨ϱ, hϱ0, hϱε, hxϱ⟩ : ∃ ϱ : ℝ, 0 < ϱ ∧ ϱ < ε ∧ x < ENNReal.ofReal ϱ := by
    have h1 : (ϱ' : ℝ) < ε := by
      rw [← ENNReal.ofReal_coe_nnreal] at hxϱ
      exact (ENNReal.ofReal_lt_ofReal_iff hε).1 hxϱ
    refine ⟨((ϱ' : ℝ) + ε) / 2, by positivity, by linarith, hϱ'.trans ?_⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  refine hxϱ.trans_le ?_
  have hsub : Metric.ball (0 : TangentSpace I p) ϱ ⊆ Metric.ball 0 ε := Metric.ball_subset_ball hϱε.le
  have hsub' : Metric.closedBall (0 : TangentSpace I p) ϱ ⊆ Metric.ball 0 ε :=
    Metric.closedBall_subset_ball hϱε
  have hK : IsClosed (riemannianExp I M p '' Metric.closedBall 0 ϱ) :=
    (isCompact_riemannianExp_image_closedBall p (hsub'.trans h.subset_expDomain)).isClosed
  have hO : IsOpen (riemannianExp I M p '' Metric.ball 0 ϱ) := (h.ball hsub hϱ0).isOpen_image
  -- the first time `t₁`
  have hB : IsCompact (Icc a b ∩ c ⁻¹' (riemannianExp I M p '' Metric.ball 0 ϱ)ᶜ) :=
    isCompact_Icc.of_isClosed_subset
      (hc.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl)
      inter_subset_left
  obtain ⟨t₀, ht₀, hout⟩ : ∃ t ∈ Icc a b, c t ∉ riemannianExp I M p '' Metric.ball 0 ε := by
    by_contra hn
    push Not at hn
    exact hex hn
  obtain ⟨t₁, ⟨ht₁, hct₁⟩, hfirst⟩ := hB.exists_isLeast
    ⟨t₀, ht₀, fun hmem ↦ hout (image_mono hsub hmem)⟩
  have hbefore : ∀ t ∈ Ico a t₁, c t ∈ riemannianExp I M p '' Metric.ball 0 ϱ := by
    intro t ht
    by_contra hn
    exact ht.2.not_ge (hfirst ⟨⟨ht.1, ht.2.le.trans ht₁.2⟩, hn⟩)
  have hat₁ : a < t₁ := by
    refine lt_of_le_of_ne ht₁.1 ?_
    rintro rfl
    exact hct₁ ⟨0, Metric.mem_ball_self hϱ0, by rw [ha, riemannianExp_zero]⟩
  -- `c t₁` lies in the closed set `exp_p (closedBall 0 ϱ)`
  have hmemK : c t₁ ∈ riemannianExp I M p '' Metric.closedBall 0 ϱ := by
    have hcl : t₁ ∈ closure (Ico a t₁) := by
      rw [closure_Ico hat₁.ne]; exact right_mem_Icc.2 hat₁.le
    have hcont : ContinuousWithinAt c (Ico a t₁) t₁ :=
      (hc.continuousOn t₁ ht₁).mono fun t ht ↦ ⟨ht.1, ht.2.le.trans ht₁.2⟩
    exact hK.closure_subset_iff.2 (image_mono Metric.ball_subset_closedBall)
      (hcont.mem_closure hcl hbefore)
  obtain ⟨w, hw, hwt⟩ := hmemK
  have hwn : ‖w‖ = ϱ := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hw) (not_lt.1 fun hlt ↦ hct₁ ?_)
    exact ⟨w, mem_ball_zero_iff.2 hlt, hwt⟩
  have hU : MapsTo c (Icc a t₁) (riemannianExp I M p '' Metric.ball 0 ε) := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact ⟨w, hsub' hw, hwt⟩
    · exact image_mono hsub (hbefore t ⟨ht.1, hlt⟩)
  have hle := radius_le h (hc.mono le_rfl hat₁ ht₁.2) hU le_rfl hat₁.le le_rfl
  rw [← hwt, h.riemannianLog_riemannianExp (hsub' hw), hwn, ha, h.riemannianLog_self, norm_zero,
    sub_zero] at hle
  exact hle.trans (pathELength_mono le_rfl ht₁.2)

/-- If `c` begins at `p`, stays in `U` and has the length `r(c(b))`, then every part of `c` has the
length by which `r ∘ c` increases on it. -/
theorem tight (h : IsNormalDomain I M p U) (hc : IsPiecewiseContMDiffOn I 1 c a b)
    (hU : MapsTo c (Icc a b) (riemannianExp I M p '' U)) (ha : c a = p)
    (hL : pathELength I c a b = ENNReal.ofReal ‖riemannianLog I M p U (c b)‖)
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    ‖riemannianLog I M p U (c s)‖ ≤ ‖riemannianLog I M p U (c t)‖ ∧
      pathELength I c s t =
        ENNReal.ofReal (‖riemannianLog I M p U (c t)‖ - ‖riemannianLog I M p U (c s)‖) := by
  have h1 := radius_le h hc hU le_rfl has (hst.trans htb)
  have h2 := radius_le h hc hU has hst htb
  have h3 := radius_le h hc hU (has.trans hst) htb le_rfl
  rw [ha, h.riemannianLog_self, norm_zero, sub_zero] at h1
  have hsum : pathELength I c a s + pathELength I c s t + pathELength I c t b =
      ENNReal.ofReal ‖riemannianLog I M p U (c b)‖ := by
    rw [pathELength_add has hst, pathELength_add (has.trans hst) htb, hL]
  have hfin : pathELength I c a s + pathELength I c s t + pathELength I c t b ≠ ⊤ := by
    rw [hsum]; exact ENNReal.ofReal_ne_top
  obtain ⟨⟨f1, f2⟩, f3⟩ := (ENNReal.add_ne_top.1 hfin).imp_left ENNReal.add_ne_top.1
  rw [← ENNReal.ofReal_toReal f1, ← ENNReal.ofReal_toReal f2, ← ENNReal.ofReal_toReal f3,
    ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg, ENNReal.ofReal_eq_ofReal_iff (add_nonneg (add_nonneg
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) (norm_nonneg _)] at hsum
  rw [ENNReal.ofReal_le_iff_le_toReal f1] at h1
  rw [ENNReal.ofReal_le_iff_le_toReal f2] at h2
  rw [ENNReal.ofReal_le_iff_le_toReal f3] at h3
  have h0 : 0 ≤ (pathELength I c s t).toReal := ENNReal.toReal_nonneg
  have heq : (pathELength I c s t).toReal =
    ‖riemannianLog I M p U (c t)‖ - ‖riemannianLog I M p U (c s)‖ := by linarith
  exact ⟨by linarith, by rw [← heq, ENNReal.ofReal_toReal f2]⟩

/-- On a `C¹` piece `(w/|w|)' = w'/|w| - |w|' w/|w|² = 0`, since `w' = |w|' w/|w|`. -/
theorem direction_piece (h : IsNormalDomain I M p U) {u v : ℝ} (huv : u < v)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I 1 c (Icc u v)) (hU : MapsTo c (Icc u v) (riemannianExp I M p '' U))
    (hT : ∀ s t, u ≤ s → s ≤ t → t ≤ v →
      ‖riemannianLog I M p U (c s)‖ ≤ ‖riemannianLog I M p U (c t)‖ ∧ pathELength I c s t =
        ENNReal.ofReal (‖riemannianLog I M p U (c t)‖ - ‖riemannianLog I M p U (c s)‖))
    {s t : ℝ} (hus : u ≤ s) (hst : s ≤ t) (htv : t ≤ v) (hs : riemannianLog I M p U (c s) ≠ 0) :
    ‖riemannianLog I M p U (c t)‖⁻¹ • riemannianLog I M p U (c t) =
      ‖riemannianLog I M p U (c s)‖⁻¹ • riemannianLog I M p U (c s) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  set w : ℝ → TangentSpace I p := fun τ ↦ riemannianLog I M p U (c τ) with hw
  have hsub : Icc s t ⊆ Icc u v := Icc_subset_Icc hus htv
  have hwc : ContinuousOn w (Icc s t) := (continuousOn_radius h hc.continuousOn hU).mono hsub
  have hw0 : ∀ τ ∈ Icc s t, w τ ≠ 0 := fun τ hτ ↦ norm_pos_iff.1
    ((norm_pos_iff.2 hs).trans_le (hT s τ hus hτ.1 (hτ.2.trans htv)).1)
  have hσ : ContinuousOn (fun τ ↦ ‖curveVelocityWithin I c (Icc u v) τ‖) (Icc u v) :=
    hc.continuousOn_norm_curveVelocityWithin (uniqueDiffOn_Icc huv).uniqueMDiffOn
  -- `|w(x)| = |w(s)| + ∫_s^x |c'|`
  have hint : ∀ x ∈ Icc s t, ‖w x‖ = ‖w s‖ + ∫ τ in s..x, ‖curveVelocityWithin I c (Icc u v) τ‖ := by
    intro x hx
    obtain ⟨h1, h2⟩ := hT s x hus hx.1 (hx.2.trans htv)
    rw [hc.pathELength_eq_ofReal_integral_norm_curveVelocityWithin
      (Icc_subset_Icc hus (hx.2.trans htv)), ENNReal.ofReal_eq_ofReal_iff
      (intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ norm_nonneg _) (sub_nonneg.2 h1)] at h2
    rw [h2]
    simp [hw]
  have hderiv : ∀ τ ∈ Ioo s t, HasDerivAt (fun τ ↦ ‖w τ‖⁻¹ • w τ) 0 τ := by
    intro τ hτ
    have hτ' := hsub (Ioo_subset_Icc_self hτ)
    have hN : Icc u v ∈ 𝓝 τ := Icc_mem_nhds (hus.trans_lt hτ.1) (hτ.2.trans_le htv)
    have hwτ := hw0 τ (Ioo_subset_Icc_self hτ)
    obtain ⟨w', r', h1, h2, -, h4⟩ := radial_curve h
      (((hc τ hτ').contMDiffAt hN).mdifferentiableAt one_ne_zero) (hU hτ') (fun hp ↦ hwτ (by
        simp only [hw, hp, h.riemannianLog_self]))
    have hFTC : HasDerivAt (fun x ↦ ‖w s‖ + ∫ y in s..x, ‖curveVelocityWithin I c (Icc u v) y‖)
        ‖curveVelocityWithin I c (Icc u v) τ‖ τ :=
      (intervalIntegral.integral_hasDerivAt_right
        ((hσ.mono (Icc_subset_Icc hus hτ'.2)).intervalIntegrable_of_Icc hτ.1.le)
        ((hσ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ
          ⟨hus.trans_lt hτ.1, hτ.2.trans_le htv⟩) (hσ.continuousAt hN)).const_add _
    have hr' : r' = ‖curveVelocity I c τ‖ := by
      rw [← curveVelocityWithin_of_mem_nhds hN]
      refine h2.unique (hFTC.congr_of_eventuallyEq ?_)
      filter_upwards [Icc_mem_nhds hτ.1 hτ.2] with x hx using hint x hx
    have hn : ‖w τ‖ ≠ 0 := norm_ne_zero_iff.2 hwτ
    refine ((h2.inv hn).smul h1).congr_deriv ?_
    rw [h4 hr']
    change ‖w τ‖⁻¹ • (r' * ‖w τ‖⁻¹) • w τ + (-r' / ‖w τ‖ ^ 2) • w τ = 0
    rw [smul_smul, ← add_smul]
    convert zero_smul ℝ (w τ) using 2
    field_simp
    ring
  have hgc : ContinuousOn (fun τ ↦ ‖w τ‖⁻¹ • w τ) (Icc s t) :=
    (hwc.norm.inv₀ fun τ hτ ↦ norm_ne_zero_iff.2 (hw0 τ hτ)).smul hwc
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst hgc hderiv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at h0
  exact sub_eq_zero.1 h0.symm

/-- The direction of `w` is constant from the first time on at which `w ≠ 0`. -/
theorem direction (h : IsNormalDomain I M p U) (hc : IsPiecewiseContMDiffOn I 1 c a b)
    (hU : MapsTo c (Icc a b) (riemannianExp I M p '' U))
    (hT : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖riemannianLog I M p U (c s)‖ ≤ ‖riemannianLog I M p U (c t)‖ ∧ pathELength I c s t =
        ENNReal.ofReal (‖riemannianLog I M p U (c t)‖ - ‖riemannianLog I M p U (c s)‖)) :
    ∀ s t, a ≤ s → s ≤ t → t ≤ b → riemannianLog I M p U (c s) ≠ 0 →
    ‖riemannianLog I M p U (c t)‖⁻¹ • riemannianLog I M p U (c t) =
      ‖riemannianLog I M p U (c s)‖⁻¹ • riemannianLog I M p U (c s) := by
  revert hU hT
  refine hc.induction_on (P := fun a b ↦ MapsTo c (Icc a b) (riemannianExp I M p '' U) →
    (∀ s t, a ≤ s → s ≤ t → t ≤ b →
      ‖riemannianLog I M p U (c s)‖ ≤ ‖riemannianLog I M p U (c t)‖ ∧ pathELength I c s t =
        ENNReal.ofReal (‖riemannianLog I M p U (c t)‖ - ‖riemannianLog I M p U (c s)‖)) →
    ∀ s t, a ≤ s → s ≤ t → t ≤ b → riemannianLog I M p U (c s) ≠ 0 →
    ‖riemannianLog I M p U (c t)‖⁻¹ • riemannianLog I M p U (c t) =
      ‖riemannianLog I M p U (c s)‖⁻¹ • riemannianLog I M p U (c s))
    (fun u v huv hγ hU hT s t hus hst htv hs ↦ direction_piece h huv hγ hU hT hus hst htv hs) ?_
  intro u v x huv hvx h1 h2 hU hT s t hus hst htx hs
  have h1 := h1 (hU.mono_left (Icc_subset_Icc_right hvx.le))
    fun s t hs hst ht ↦ hT s t hs hst (ht.trans hvx.le)
  have h2 := h2 (hU.mono_left (Icc_subset_Icc_left huv.le))
    fun s t hs hst ht ↦ hT s t (huv.le.trans hs) hst ht
  rcases le_total t v with htv | hvt
  · exact h1 s t hus hst htv hs
  · rcases le_total v s with hvs | hsv
    · exact h2 s t hvs hst htx hs
    · have hv : riemannianLog I M p U (c v) ≠ 0 := norm_pos_iff.1
        ((norm_pos_iff.2 hs).trans_le (hT s v hus hsv hvx.le).1)
      rw [h2 v t le_rfl hvt htx hv, h1 s v hus hsv le_rfl hs]

/-- Part (b). -/
theorem from_centre {ε : ℝ} (h : IsNormalDomain I M p (Metric.ball 0 ε)) {v : TangentSpace I p}
    (hv : ‖v‖ < ε) (hc : IsPiecewiseContMDiffOn I 1 c a b) (ha : c a = p)
    (hb : c b = riemannianExp I M p v) :
    ENNReal.ofReal ‖v‖ ≤ pathELength I c a b ∧
      (pathELength I c a b = ENNReal.ofReal ‖v‖ → ∃ ϱ : ℝ → ℝ, MonotoneOn ϱ (Icc a b) ∧ ϱ a = 0 ∧
        ϱ b = 1 ∧ ∀ t ∈ Icc a b, c t = riemannianExp I M p (ϱ t • v)) := by
  have hv' : v ∈ Metric.ball (0 : TangentSpace I p) ε := mem_ball_zero_iff.2 hv
  have hε : 0 < ε := (norm_nonneg v).trans_lt hv
  have hrb : riemannianLog I M p (Metric.ball 0 ε) (c b) = v := by
    rw [hb, h.riemannianLog_riemannianExp hv']
  have hab := hc.lt
  by_cases hU : MapsTo c (Icc a b) (riemannianExp I M p '' Metric.ball 0 ε)
  · refine ⟨?_, fun hL ↦ ?_⟩
    · have := radius_le h hc hU le_rfl hab.le le_rfl
      rwa [hrb, ha, h.riemannianLog_self, norm_zero, sub_zero] at this
    · have hT := fun s t has hst htb ↦ tight h hc hU ha (by rw [hL, hrb]) (s := s) (t := t) has hst htb
      by_cases hv0 : v = 0
      · -- a curve of the length `0` is constant
        subst hv0
        refine ⟨fun t ↦ (t - a) / (b - a), fun s _ t _ hst ↦ ?_, by simp,
          div_self (sub_pos.2 hab).ne', fun t ht ↦ ?_⟩
        · exact div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hab).le
        · have h1 := (hT t b ht.1 ht.2 le_rfl).1
          rw [hrb, norm_zero] at h1
          rw [smul_zero, ← riemannianExp_riemannianLog (hU ht), norm_le_zero_iff.1 h1]
      · have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
        refine ⟨fun t ↦ ‖riemannianLog I M p (Metric.ball 0 ε) (c t)‖ / ‖v‖,
          fun s hs t ht hst ↦ div_le_div_of_nonneg_right (hT s t hs.1 hst ht.2).1 hn.le, ?_, ?_,
          fun t ht ↦ ?_⟩
        · simp only [ha, h.riemannianLog_self, norm_zero, zero_div]
        · simp only [hrb, div_self hn.ne']
        · conv_lhs => rw [← riemannianExp_riemannianLog (hU ht)]
          congr 1
          beta_reduce
          by_cases h0 : riemannianLog I M p (Metric.ball 0 ε) (c t) = 0
          · rw [h0, norm_zero, zero_div, zero_smul]
          · have h1 := direction h hc hU hT t b ht.1 ht.2 le_rfl h0
            rw [hrb] at h1
            rw [div_eq_mul_inv, mul_smul, h1, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0),
              one_smul]
  · have hlt : ENNReal.ofReal ‖v‖ < pathELength I c a b :=
      ((ENNReal.ofReal_lt_ofReal_iff hε).2 hv).trans_le (escape h hc ha hU)
    exact ⟨hlt.le, fun hL ↦ absurd hL hlt.ne'⟩

end Topological

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {p : M} {c : ℝ → M} {a b : ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The distance is a lower bound for the length of curves with corners too. -/
theorem edist_le_length (hc : IsPiecewiseContMDiffOn I 1 c a b) {s t : ℝ} (has : a ≤ s)
    (hst : s ≤ t) (htb : t ≤ b) : edist (c s) (c t) ≤ pathELength I c s t := by
  rcases hst.eq_or_lt with rfl | hst
  · simp
  refine (hc.mono has hst htb).induction_on (P := fun u v ↦ edist (c u) (c v) ≤ pathELength I c u v)
    (fun u v huv hγ ↦ IsRiemannianManifold.edist_le_pathELength hγ huv.le)
    (fun u v w huv hvw h1 h2 ↦ ?_)
  rw [← pathELength_add huv.le hvw.le]
  exact (edist_triangle _ (c v) _).trans (add_le_add h1 h2)

/-! ### Step 4: the ball -/

/-- `t ↦ exp_p (t v)` has the length `|v|`, and by the third step no curve is shorter. -/
theorem dist_exp {ε : ℝ} (h : IsNormalDomain I M p (Metric.ball 0 ε)) {v : TangentSpace I p}
    (hv : ‖v‖ < ε) : dist p (riemannianExp I M p v) = ‖v‖ := by
  refine le_antisymm (dist_riemannianExp_le p v) ?_
  have h1 : ENNReal.ofReal ‖v‖ ≤ edist p (riemannianExp I M p v) := by
    rw [IsRiemannianManifold.out (I := I) p]
    exact le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦
      (from_centre h hv (.of_contMDiffOn zero_lt_one hγ) h0 h1).1
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h1
  exact h1

/-- Part (c): `U` is the ball of the radius `ε` for the distance. -/
theorem image_ball {ε : ℝ} (h : IsNormalDomain I M p (Metric.ball 0 ε)) :
    riemannianExp I M p '' Metric.ball 0 ε = {q | dist p q < ε} := by
  ext q
  refine ⟨?_, fun hq ↦ ?_⟩
  · rintro ⟨v, hv, rfl⟩
    rw [mem_ball_zero_iff] at hv
    exact (dist_exp h hv).trans_lt hv
  · by_contra hn
    have h1 : ENNReal.ofReal ε ≤ edist p q := by
      rw [IsRiemannianManifold.out (I := I) p q]
      refine le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦
        escape h (.of_contMDiffOn zero_lt_one hγ) h0 fun hm ↦ hn ?_
      rw [← h1]
      exact hm (right_mem_Icc.2 zero_le_one)
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h1
    exact h1.not_gt hq

/-! ### Step 5: minimal curves -/

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- To be a geodesic on `S` is a local property. -/
theorem geodesic_of_local {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (h : ∀ t ∈ S, ∃ S' : Set ℝ, t ∈ S' ∧ S' =ᶠ[𝓝 t] S ∧ IsGeodesicCurveOn I c S') :
    IsGeodesicCurveOn I c S := by
  have hC : ContMDiffOn 𝓘(ℝ, ℝ) I 2 c S := by
    intro t ht
    obtain ⟨S', ht', hSS', hg⟩ := h t ht
    exact (hg.contMDiffOn t ht').congr_set hSS'
  refine ⟨hS, hC, fun t ht ↦ ?_⟩
  obtain ⟨S', ht', hSS', hg⟩ := h t ht
  have h0 := hg.accelerationWithin_eq_zero t ht'
  rw [accelerationWithin_eq_zero_iff _ _ (hg.contMDiffOn.mdifferentiableOn two_ne_zero) ht'] at h0
  rw [accelerationWithin_eq_zero_iff _ _ (hC.mdifferentiableOn two_ne_zero) ht]
  have h1 : derivWithin (extChartAt I (c t) ∘ c) S' =ᶠ[𝓝 t]
      derivWithin (extChartAt I (c t) ∘ c) S :=
    (eventually_eventually_nhds.2 hSS').mono fun x hx ↦ derivWithin_congr_set hx
  rwa [h1.self_of_nhds, derivWithin_congr_set hSS', h1.derivWithin_eq_of_nhds] at h0

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M] in
/-- The length of a part of a curve with the constant speed `σ`. -/
theorem length_of_speed {σ : ℝ} (hc : IsPiecewiseContMDiffOn I 1 c a b)
    (hσ : ∀ t ∈ Ioo a b, MDifferentiableAt 𝓘(ℝ, ℝ) I c t → ‖curveVelocity I c t‖ = σ)
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    pathELength I c s t = ENNReal.ofReal σ * ENNReal.ofReal (t - s) := by
  rcases hst.eq_or_lt with rfl | hst
  · simp
  refine (hc.mono has hst htb).induction_on (P := fun u v ↦ (∀ τ ∈ Ioo u v,
    MDifferentiableAt 𝓘(ℝ, ℝ) I c τ → ‖curveVelocity I c τ‖ = σ) →
      pathELength I c u v = ENNReal.ofReal σ * ENNReal.ofReal (v - u))
    (fun u v huv hγ h ↦ pathELength_eq_of_norm_curveVelocity_eq fun τ hτ ↦ h τ hτ
      (((hγ τ (Ioo_subset_Icc_self hτ)).contMDiffAt (Icc_mem_nhds hτ.1 hτ.2)).mdifferentiableAt
        one_ne_zero))
    (fun u v w huv hvw h1 h2 h ↦ ?_) (fun τ hτ ↦ hσ τ (Ioo_subset_Ioo has htb hτ))
  rw [← pathELength_add huv.le hvw.le, h1 fun τ hτ ↦ h τ (Ioo_subset_Ioo_right hvw.le hτ),
    h2 fun τ hτ ↦ h τ (Ioo_subset_Ioo_left huv.le hτ), ← mul_add,
    ← ENNReal.ofReal_add (sub_nonneg.2 huv.le) (sub_nonneg.2 hvw.le)]
  congr 2
  ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- Each part of a minimal curve is minimal. -/
theorem part_minimal (hc : IsPiecewiseContMDiffOn I 1 c a b)
    (hmin : pathELength I c a b = edist (c a) (c b)) {s t : ℝ} (has : a ≤ s) (hst : s ≤ t)
    (htb : t ≤ b) : pathELength I c s t = edist (c s) (c t) := by
  refine le_antisymm ?_ (edist_le_length hc has hst htb)
  have h1 := edist_le_length hc le_rfl has (hst.trans htb)
  have h3 := edist_le_length hc (has.trans hst) htb le_rfl
  have hsum : pathELength I c a s + pathELength I c s t + pathELength I c t b =
      edist (c a) (c b) := by
    rw [pathELength_add has hst, pathELength_add (has.trans hst) htb, hmin]
  have hfin : pathELength I c a s + pathELength I c s t + pathELength I c t b ≠ ⊤ := by
    rw [hsum]; exact edist_ne_top _ _
  obtain ⟨⟨f1, f2⟩, f3⟩ := (ENNReal.add_ne_top.1 hfin).imp_left ENNReal.add_ne_top.1
  have htri : edist (c a) (c b) ≤ pathELength I c a s + edist (c s) (c t) + pathELength I c t b :=
    (edist_triangle4 _ (c s) (c t) _).trans (add_le_add (add_le_add h1 le_rfl) h3)
  rw [← hsum] at htri
  have h4 := ENNReal.le_of_add_le_add_right f3 htri
  exact ENNReal.le_of_add_le_add_left f1 h4

/-- The local statement: between two times with values in `W`, a minimal curve with the constant speed
`σ > 0` is `t ↦ exp_{c(t₁)} ((t - t₁)/(t₂ - t₁) v)`. -/
theorem geodesic_between {W : Set M} {δ σ : ℝ} (hσ0 : 0 < σ)
    (hW : ∀ q ∈ W, IsNormalDomain I M q (Metric.ball 0 δ) ∧
      W ⊆ riemannianExp I M q '' Metric.ball 0 δ)
    (hc : IsPiecewiseContMDiffOn I 1 c a b)
    (hmin : ∀ s t, a ≤ s → s ≤ t → t ≤ b → pathELength I c s t = edist (c s) (c t))
    (hlen : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      pathELength I c s t = ENNReal.ofReal σ * ENNReal.ofReal (t - s))
    {t₁ t₂ : ℝ} (h₁ : a ≤ t₁) (h₁₂ : t₁ < t₂) (h₂ : t₂ ≤ b) (hc₁ : c t₁ ∈ W) (hc₂ : c t₂ ∈ W) :
    IsGeodesicCurveOn I c (Icc t₁ t₂) := by
  obtain ⟨hN, hsub⟩ := hW _ hc₁
  obtain ⟨v, hv, hvt⟩ := hsub hc₂
  have hvδ : ‖v‖ < δ := mem_ball_zero_iff.1 hv
  have hd : ∀ s t, a ≤ s → s ≤ t → t ≤ b → dist (c s) (c t) = σ * (t - s) := by
    intro s t h h' h''
    have h3 := (hmin s t h h' h'').symm.trans (hlen s t h h' h'')
    rwa [edist_dist, ← ENNReal.ofReal_mul hσ0.le, ENNReal.ofReal_eq_ofReal_iff dist_nonneg
      (mul_nonneg hσ0.le (sub_nonneg.2 h'))] at h3
  have hdv : dist (c t₁) (c t₂) = ‖v‖ := by rw [← hvt]; exact dist_exp hN hvδ
  obtain ⟨ϱ, hmono, hϱ₁, hϱ₂, hϱ⟩ := (from_centre hN hvδ (hc.mono h₁ h₁₂ h₂) rfl hvt.symm).2
    (by rw [hmin _ _ h₁ h₁₂.le h₂, edist_dist, hdv])
  have h12 : 0 < t₂ - t₁ := sub_pos.2 h₁₂
  have hvn : ‖v‖ = σ * (t₂ - t₁) := hdv.symm.trans (hd _ _ h₁ h₁₂.le h₂)
  have hv0 : 0 < ‖v‖ := by rw [hvn]; positivity
  have hϱt : ∀ t ∈ Icc t₁ t₂, ϱ t = (t - t₁) / (t₂ - t₁) := by
    intro t ht
    have h0 : 0 ≤ ϱ t := hϱ₁ ▸ hmono (left_mem_Icc.2 h₁₂.le) ht ht.1
    have h1 : ϱ t ≤ 1 := hϱ₂ ▸ hmono ht (right_mem_Icc.2 h₁₂.le) ht.2
    have h3 : ‖ϱ t • v‖ = ϱ t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg h0]
    have h4 := hd t₁ t h₁ ht.1 (ht.2.trans h₂)
    rw [hϱ t ht, dist_exp hN (by rw [h3]; nlinarith), h3, hvn] at h4
    rw [eq_div_iff h12.ne']
    exact mul_left_cancel₀ hσ0.ne' (by linarith)
  have hgeo := (hN.isGeodesicCurveOn_riemannianExp_smul_Icc hv).comp_affine (u := Icc t₁ t₂)
    (t₂ - t₁)⁻¹ (-(t₁ / (t₂ - t₁))) (uniqueDiffOn_Icc h₁₂) (fun t ht ↦ by
      have : (t₂ - t₁)⁻¹ * t + -(t₁ / (t₂ - t₁)) = (t - t₁) / (t₂ - t₁) := by ring
      beta_reduce
      rw [this]
      exact ⟨div_nonneg (sub_nonneg.2 ht.1) h12.le, (div_le_one h12).2 (by linarith [ht.2])⟩)
  refine hgeo.congr fun t ht ↦ ?_
  rw [hϱ t ht, hϱt t ht]
  simp only [comp_apply]
  congr 2
  ring

/-- Part (d), where the constant speed is expressed by the lengths of the parts of the curve. -/
theorem minimal_geodesic {σ : ℝ} (hc : IsPiecewiseContMDiffOn I 1 c a b)
    (hlen : ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      pathELength I c s t = ENNReal.ofReal σ * ENNReal.ofReal (t - s))
    (hmin : pathELength I c a b = edist (c a) (c b)) : IsGeodesicCurveOn I c (Icc a b) := by
  have hmin' := fun s t h1 h2 h3 ↦ part_minimal hc hmin (s := s) (t := t) h1 h2 h3
  have hab := hc.lt
  rcases le_or_gt σ 0 with hσ0 | hσ0
  · -- the speed is `0`, and `c` is constant
    have hconst : ∀ t ∈ Icc a b, c t = c a := fun t ht ↦ by
      have h := (hmin' a t le_rfl ht.1 ht.2).symm.trans (hlen a t le_rfl ht.1 ht.2)
      rw [ENNReal.ofReal_of_nonpos hσ0, zero_mul] at h
      exact (edist_eq_zero.1 h).symm
    have : IsGeodesicCurveOn I (fun _ : ℝ ↦ c a) (Icc a b) :=
      ⟨uniqueDiffOn_Icc hab, contMDiffOn_const, fun t _ ↦ accelerationWithin_const _ _ _ _⟩
    exact this.congr hconst
  · refine geodesic_of_local (uniqueDiffOn_Icc hab) fun t₀ ht₀ ↦ ?_
    obtain ⟨W, hWo, hpW, δ, hδ, hW, -⟩ := Exponential.uniform (I := I) (c t₀)
    have hW' : ∀ q ∈ W, IsNormalDomain I M q (Metric.ball 0 δ) ∧
        W ⊆ riemannianExp I M q '' Metric.ball 0 δ := fun q hq ↦
      ⟨⟨Metric.isOpen_ball, Metric.mem_ball_self hδ, (convex_ball _ _).starConvex
        (Metric.mem_ball_self hδ), (hW q hq).1, (hW q hq).2.1, (hW q hq).2.2.1⟩, (hW q hq).2.2.2.2⟩
    -- an interval around `t₀` which `c` maps to `W`
    obtain ⟨η, hη, hηW⟩ := Metric.mem_nhdsWithin_iff.1
      (hc.continuousOn t₀ ht₀ (hWo.mem_nhds hpW))
    have h1 : c (max a (t₀ - η / 2)) ∈ W := hηW ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · linarith [le_max_right a (t₀ - η / 2)]
      · linarith [max_le ht₀.1 (show t₀ - η / 2 ≤ t₀ by linarith)],
      le_max_left _ _, max_le hab.le (by linarith [ht₀.2])⟩
    have h2 : c (min b (t₀ + η / 2)) ∈ W := hηW ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · linarith [le_min ht₀.2 (show t₀ ≤ t₀ + η / 2 by linarith)]
      · linarith [min_le_right b (t₀ + η / 2)],
      le_min hab.le (by linarith [ht₀.1]), min_le_left _ _⟩
    have hlt : max a (t₀ - η / 2) < min b (t₀ + η / 2) :=
      max_lt (lt_min hab (by linarith [ht₀.1])) (lt_min (by linarith [ht₀.2]) (by linarith))
    refine ⟨Icc (max a (t₀ - η / 2)) (min b (t₀ + η / 2)),
      ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩, ?_,
      geodesic_between hσ0 hW' hc hmin' hlen (le_max_left _ _) hlt (min_le_left _ _) h1 h2⟩
    filter_upwards [Icc_mem_nhds (show t₀ - η / 2 < t₀ by linarith)
      (show t₀ < t₀ + η / 2 by linarith)] with t ht
    exact ⟨fun h ↦ ⟨(le_max_left _ _).trans h.1, h.2.trans (min_le_left _ _)⟩,
      fun h ↦ ⟨max_le h.1 ht.1, le_min h.2 ht.2⟩⟩

/-- Certificate of `geo.riemannian.geodesics.proof`. Let `exp_p` be a diffeomorphism from the ball of
the radius `ε` onto an open set `U`. (a) The lemma of Gauss. (b) Piecewise `C¹` curves from `p` to
`exp_p v` have at least the length `|v|`, with equality only for `t ↦ exp_p (ϱ(t) v)` with `ϱ`
monotone from `0` to `1`; and curves from `p` that leave `U` have at least the length `ε`.
(c) `U` is the ball for the distance, and `d(p, exp_p v) = |v|`. (d) A minimal piecewise `C¹` curve
with constant speed (off its corners) is a geodesic; in particular it is `C²`. -/
theorem main {ε : ℝ} (h : IsNormalDomain I M p (Metric.ball 0 ε)) :
    (∀ v w : TangentSpace I p, ‖v‖ < ε →
      inner ℝ (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v v)
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w) = inner ℝ v w) ∧
    ((∀ v : TangentSpace I p, ‖v‖ < ε → ∀ (c : ℝ → M) (a b : ℝ),
        IsPiecewiseContMDiffOn I 1 c a b → c a = p → c b = riemannianExp I M p v →
        ENNReal.ofReal ‖v‖ ≤ pathELength I c a b ∧
        (pathELength I c a b = ENNReal.ofReal ‖v‖ → ∃ ϱ : ℝ → ℝ, MonotoneOn ϱ (Icc a b) ∧ ϱ a = 0 ∧
          ϱ b = 1 ∧ ∀ t ∈ Icc a b, c t = riemannianExp I M p (ϱ t • v))) ∧
      ∀ (c : ℝ → M) (a b : ℝ), IsPiecewiseContMDiffOn I 1 c a b → c a = p →
        ¬ MapsTo c (Icc a b) (riemannianExp I M p '' Metric.ball 0 ε) →
        ENNReal.ofReal ε ≤ pathELength I c a b) ∧
    (riemannianExp I M p '' Metric.ball 0 ε = {q | dist p q < ε} ∧
      ∀ v : TangentSpace I p, ‖v‖ < ε → dist p (riemannianExp I M p v) = ‖v‖) ∧
    ∀ (c : ℝ → M) (a b σ : ℝ), IsPiecewiseContMDiffOn I 1 c a b →
      (∀ t ∈ Ioo a b, MDifferentiableAt 𝓘(ℝ, ℝ) I c t → ‖curveVelocity I c t‖ = σ) →
      pathELength I c a b = edist (c a) (c b) → IsGeodesicCurveOn I c (Icc a b) :=
  ⟨fun _ w hv ↦ gauss (h.subset_expDomain (mem_ball_zero_iff.2 hv)) w,
    ⟨fun _ hv _ _ _ hc ha hb ↦ from_centre h hv hc ha hb, fun _ _ _ hc ha hex ↦ escape h hc ha hex⟩,
    ⟨image_ball h, fun _ hv ↦ dist_exp h hv⟩,
    fun _ _ _ _ hc hσ hmin ↦ minimal_geodesic hc
      (fun _ _ h1 h2 h3 ↦ length_of_speed hc hσ h1 h2 h3) hmin⟩

end Metric

end Arche.Lessons.Riemannian.Geodesics

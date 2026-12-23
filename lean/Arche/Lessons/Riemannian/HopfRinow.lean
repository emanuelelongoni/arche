import Arche.Lessons.Riemannian.Geodesics
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Extension
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Uniqueness

/-!
# The theorem of Hopf and Rinow

The certificate follows the four steps of the proof. It uses the certified results on the exponential
map (the uniform neighbourhoods) and on short geodesics (the small balls, and that a minimal curve
with constant speed has no corners).
-/

open Bundle CovariantDerivative Filter Function Manifold Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace Arche.Lessons.Riemannian.HopfRinow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]

/-! ### Step 1: one good point suffices for shortest geodesics -/

omit [IsRiemannianManifold I M] in
/-- Around each point `exp` is a diffeomorphism on a small ball. -/
theorem exists_normal_ball (x : M) : ∃ R : ℝ, 0 < R ∧ IsNormalDomain I M x (Metric.ball 0 R) := by
  obtain ⟨W, -, hxW, ε, hε, hW, -⟩ := Exponential.uniform (I := I) x
  exact ⟨ε, hε, Metric.isOpen_ball, Metric.mem_ball_self hε,
    (convex_ball _ _).starConvex (Metric.mem_ball_self hε), (hW x hxW).1, (hW x hxW).2.1,
    (hW x hxW).2.2.1⟩

/-- The point `m` of a small sphere around `x` that is nearest to `q` has the distance
`d(x, q) - δ` from `q`. No assumption on the domain of `exp_x` is needed. -/
theorem nearest (x q : M) (hxq : x ≠ q) : ∃ (δ : ℝ) (w : TangentSpace I x), 0 < δ ∧
    δ < dist x q ∧ ‖w‖ = δ ∧ w ∈ expDomain I M x ∧ dist x (riemannianExp I M x w) = δ ∧
      dist (riemannianExp I M x w) q = dist x q - δ := by
  obtain ⟨R, hR, hN⟩ := exists_normal_ball (I := I) x
  have hℓ : 0 < dist x q := dist_pos.2 hxq
  obtain ⟨δ, hδ, hδlt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < min R (dist x q) := exists_between (lt_min hR hℓ)
  have hδR : δ < R := hδlt.trans_le (min_le_left _ _)
  have hδℓ : δ < dist x q := hδlt.trans_le (min_le_right _ _)
  have hdom : Metric.sphere (0 : TangentSpace I x) δ ⊆ expDomain I M x := fun w hw ↦
    hN.subset_expDomain (mem_ball_zero_iff.2 (by rwa [mem_sphere_zero_iff_norm.1 hw]))
  have hcomp : IsCompact (riemannianExp I M x '' Metric.sphere 0 δ) :=
    isCompact_riemannianExp_image_sphere x hdom
  -- every curve from `x` to `q` meets the sphere
  have hmeet : ∀ γ : ℝ → M, γ 0 = x → γ 1 = q → ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) →
      ∃ t ∈ Icc (0 : ℝ) 1, dist x (γ t) = δ ∧ γ t ∈ riemannianExp I M x '' Metric.sphere 0 δ := by
    intro γ h0 h1 hγ
    have hcont : ContinuousOn (fun t ↦ dist x (γ t)) (Icc 0 1) :=
      (continuous_const.dist continuous_id : Continuous fun y : M ↦ dist x y).comp_continuousOn
        hγ.continuousOn
    obtain ⟨t, ht, hd⟩ := intermediate_value_Icc zero_le_one hcont
      (show δ ∈ Icc (dist x (γ 0)) (dist x (γ 1)) by
        rw [h0, h1, dist_self]; exact ⟨hδ.le, hδℓ.le⟩)
    have hmem : γ t ∈ riemannianExp I M x '' Metric.ball 0 R := by
      rw [Geodesics.image_ball hN]
      exact (show dist x (γ t) = δ from hd).trans_lt hδR
    obtain ⟨w, hw, hwt⟩ := hmem
    refine ⟨t, ht, hd, w, ?_, hwt⟩
    rw [mem_sphere_zero_iff_norm, ← Geodesics.dist_exp hN (mem_ball_zero_iff.1 hw), hwt]
    exact hd
  have hne : (riemannianExp I M x '' Metric.sphere 0 δ).Nonempty := by
    have hfin : riemannianEDist I x q < ⊤ := by
      rw [← IsRiemannianManifold.out (I := I) x q]; exact edist_lt_top _ _
    obtain ⟨γ, h0, h1, hγ, -⟩ := exists_lt_of_riemannianEDist_lt hfin
    obtain ⟨t, -, -, ht⟩ := hmeet γ h0 h1 hγ
    exact ⟨_, ht⟩
  obtain ⟨m, ⟨w, hw, rfl⟩, hmin⟩ := hcomp.exists_isMinOn hne
    (continuous_id.dist continuous_const : Continuous fun y : M ↦ dist y q).continuousOn
  have hwn : ‖w‖ = δ := mem_sphere_zero_iff_norm.1 hw
  have hdw : dist x (riemannianExp I M x w) = δ := by
    rw [Geodesics.dist_exp hN (by rwa [hwn]), hwn]
  refine ⟨δ, w, hδ, hδℓ, hwn, hdom hw, hdw, le_antisymm ?_ ?_⟩
  · -- `ℓ ≥ δ + d(m, q)`
    have h : ENNReal.ofReal (δ + dist (riemannianExp I M x w) q) ≤ edist x q := by
      rw [IsRiemannianManifold.out (I := I) x q]
      refine le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
      obtain ⟨t, ht, hd, hts⟩ := hmeet γ h0 h1 hγ
      have hc : IsPiecewiseContMDiffOn I 1 γ 0 1 := .of_contMDiffOn zero_lt_one hγ
      rw [← pathELength_add ht.1 ht.2, ENNReal.ofReal_add hδ.le dist_nonneg]
      refine add_le_add ?_ ?_
      · have := Geodesics.edist_le_length hc le_rfl ht.1 ht.2
        rwa [h0, edist_dist, hd] at this
      · have h3 := Geodesics.edist_le_length hc ht.1 ht.2 le_rfl
        rw [h1, edist_dist] at h3
        exact (ENNReal.ofReal_le_ofReal (hmin hts)).trans h3
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h
    linarith
  · have := dist_triangle x (riemannianExp I M x w) q
    linarith

/-- If `c = c_u` with `|u| = 1` is defined on `[0, τ]` and beyond, `d(p, c(τ))` is continued by a
geodesic of the length `δ'` from `c(τ)` to `m'`, and `d(p, m') ≥ τ + δ'`, then the broken curve is
minimal. So it has no corner, and `m' = c(τ + δ')`. -/
theorem no_corner {p : M} {u : TangentSpace I p} (hu : ‖u‖ = 1)
    (hJ : geodesicInterval I M p u = univ) {c : ℝ → M} (hc : c = maximalGeodesic I M p u)
    {τ δ' : ℝ} (hτ : 0 < τ) (hδ' : 0 < δ') {w : TangentSpace I (c τ)} (hw : ‖w‖ = δ')
    (hwd : w ∈ expDomain I M (c τ)) (hd : τ + δ' ≤ dist p (riemannianExp I M (c τ) w)) :
    riemannianExp I M (c τ) w = c (τ + δ') := by
  -- the second part, `t ↦ exp_{c(τ)} ((t - τ) u')` with `|u'| = 1`
  let u' : TangentSpace I (c τ) := δ'⁻¹ • w
  have hu' : ‖u'‖ = 1 := by
    rw [norm_smul, hw, norm_inv, Real.norm_of_nonneg hδ'.le, inv_mul_cancel₀ hδ'.ne']
  have hsm : δ' • u' = w := smul_inv_smul₀ hδ'.ne' w
  have hmem : δ' ∈ geodesicInterval I M (c τ) u' :=
    (Exponential.geodesic_eq_exp _ _ _).1.2 (by rwa [hsm])
  have hsub : Icc 0 δ' ⊆ geodesicInterval I M (c τ) u' :=
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval hmem
  let e := maximalGeodesic I M (c τ) u'
  have heδ : e δ' = riemannianExp I M (c τ) w := by
    rw [← hsm]; exact (Exponential.geodesic_eq_exp _ _ _).2 hmem
  let γ : ℝ → M := fun t ↦ if t ≤ τ then c t else e (t - τ)
  have hγ1 : EqOn γ c (Iic τ) := fun t ht ↦ ite_eq_left ht
  have hγ2 : EqOn γ (e ∘ fun t ↦ 1 * t + -τ) (Ici τ) := by
    intro t ht
    rcases (show τ ≤ t from ht).eq_or_lt with rfl | hlt
    · simp only [γ, le_refl, ite_true, comp_apply, one_mul, add_neg_cancel, e, maximalGeodesic_zero]
    · simp only [γ, not_le.2 hlt, ite_false, comp_apply, one_mul, sub_eq_add_neg]
  have hcg : IsGeodesicCurveOn I c univ := by
    rw [hc, ← hJ]; exact (Exponential.maximal_isGeodesic p u).isGeodesicCurveOn
  have heg : IsGeodesicCurveOn I (e ∘ fun t ↦ 1 * t + -τ) (Icc τ (τ + δ')) :=
    (Exponential.maximal_isGeodesic (c τ) u').isGeodesicCurveOn.comp_affine 1 (-τ)
      (uniqueDiffOn_Icc (by linarith)) (fun t ht ↦ hsub ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hpw : IsPiecewiseContMDiffOn I 1 γ 0 (τ + δ') :=
    (IsPiecewiseContMDiffOn.of_contMDiffOn hτ (((hcg.contMDiffOn.of_le (by norm_num)).mono
      (subset_univ _)).congr fun t ht ↦ hγ1 ht.2)).trans
      (.of_contMDiffOn (by linarith) ((heg.contMDiffOn.of_le (by norm_num)).congr
        fun t ht ↦ hγ2 ht.1))
  -- its parts have the length `t - s`
  have hlen1 : ∀ s t, 0 ≤ s → s ≤ t → t ≤ τ → pathELength I γ s t = ENNReal.ofReal (t - s) := by
    intro s t _ _ ht
    rw [pathELength_congr (hγ1.mono fun x hx ↦ hx.2.trans ht), hc,
      pathELength_maximalGeodesic (hJ ▸ mem_univ s) (hJ ▸ mem_univ t), ← ofReal_norm, hu,
      ENNReal.ofReal_one, one_mul]
  have hlen2 : ∀ s t, τ ≤ s → s ≤ t → t ≤ τ + δ' → pathELength I γ s t = ENNReal.ofReal (t - s) := by
    intro s t hs hst ht
    have hs' : 1 * s + -τ ∈ geodesicInterval I M (c τ) u' := hsub ⟨by linarith, by linarith⟩
    have ht' : 1 * t + -τ ∈ geodesicInterval I M (c τ) u' := hsub ⟨by linarith, by linarith⟩
    rw [pathELength_congr (hγ2.mono fun x hx ↦ hs.trans hx.1),
      pathELength_comp_of_monotoneOn (f := fun t ↦ 1 * t + -τ) hst
        (fun x _ y _ hxy ↦ by dsimp only; linarith) (by fun_prop)
        ((Exponential.maximal_isGeodesic (c τ) u').isGeodesicCurveOn.mdifferentiableOn.mono
          (ordConnected_geodesicInterval.out hs' ht')),
      pathELength_maximalGeodesic hs' ht', ← ofReal_norm, hu', ENNReal.ofReal_one, one_mul]
    congr 1
    ring
  have hlen : ∀ s t, 0 ≤ s → s ≤ t → t ≤ τ + δ' →
      pathELength I γ s t = ENNReal.ofReal 1 * ENNReal.ofReal (t - s) := by
    intro s t hs hst ht
    rw [ENNReal.ofReal_one, one_mul]
    rcases le_total t τ with h1 | h1
    · exact hlen1 s t hs hst h1
    rcases le_total τ s with h2 | h2
    · exact hlen2 s t h2 hst ht
    rw [← pathELength_add h2 h1, hlen1 s τ hs h2 le_rfl, hlen2 τ t le_rfl h1 ht,
      ← ENNReal.ofReal_add (sub_nonneg.2 h2) (sub_nonneg.2 h1)]
    congr 1
    ring
  have hγ0 : γ 0 = p := (hγ1 hτ.le).trans (hc ▸ maximalGeodesic_zero p u)
  have hγe : γ (τ + δ') = riemannianExp I M (c τ) w := by
    rw [hγ2 (show τ ≤ τ + δ' by linarith), ← heδ]
    simp only [comp_apply, one_mul, add_neg_cancel_comm]
  -- so it is minimal, and a geodesic
  have hmin : pathELength I γ 0 (τ + δ') = edist (γ 0) (γ (τ + δ')) := by
    refine le_antisymm ?_ (Geodesics.edist_le_length hpw le_rfl (by linarith) le_rfl)
    rw [hlen 0 _ le_rfl (by linarith) le_rfl, hγ0, hγe, ENNReal.ofReal_one, one_mul, sub_zero,
      edist_dist]
    exact ENNReal.ofReal_le_ofReal hd
  have hgeo := Geodesics.minimal_geodesic hpw hlen hmin
  -- by uniqueness it is the continuation of `c`
  have hS : UniqueDiffOn ℝ (Icc 0 (τ + δ')) := uniqueDiffOn_Icc (by linarith)
  have h0S : (0 : ℝ) ∈ Icc 0 (τ + δ') := ⟨le_rfl, by linarith⟩
  have hlift : curveVelocityLiftWithin I γ (Icc 0 (τ + δ')) 0 =
      curveVelocityLiftWithin I c (Icc 0 (τ + δ')) 0 := by
    have : γ =ᶠ[𝓝[Icc 0 (τ + δ')] 0] c :=
      (hγ1.eventuallyEq_of_mem (Iic_mem_nhds hτ)).filter_mono nhdsWithin_le_nhds
    exact this.curveVelocityLiftWithin_eq (hγ1 hτ.le)
  have := hgeo.eqOn_of_curveVelocityLiftWithin_eq (hcg.mono hS (subset_univ _))
    isPreconnected_Icc h0S hlift (right_mem_Icc.2 (by linarith))
  exact hγe.symm.trans this

/-- If `exp_p` is defined on `T_pM`, then every `q` is `exp_p v` with `|v| = d(p, q)`. -/
theorem joined {p : M} (hp : expDomain I M p = univ) (q : M) :
    ∃ v : TangentSpace I p, riemannianExp I M p v = q ∧ ‖v‖ = dist p q := by
  rcases eq_or_ne p q with rfl | hpq
  · exact ⟨0, riemannianExp_zero p, by simp⟩
  obtain ⟨δ, w, hδ, hδℓ, hwn, -, -, hwq⟩ := nearest (I := I) p q hpq
  set ℓ := dist p q
  let u : TangentSpace I p := δ⁻¹ • w
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, hwn, norm_inv, Real.norm_of_nonneg hδ.le, inv_mul_cancel₀ hδ.ne']
  have hJ : geodesicInterval I M p u = univ := eq_univ_of_forall fun t ↦
    (Exponential.geodesic_eq_exp p u t).1.2 (hp ▸ mem_univ _)
  have hc : Continuous (maximalGeodesic I M p u) := continuousOn_univ.1
    (hJ ▸ (Exponential.maximal_isGeodesic p u).isGeodesicCurveOn.continuousOn)
  -- the set `A` and its largest element
  have hA : IsCompact {t | t ∈ Icc δ ℓ ∧ dist (maximalGeodesic I M p u t) q = ℓ - t} :=
    isCompact_Icc.inter_right (isClosed_eq (hc.dist continuous_const)
      (continuous_const.sub continuous_id))
  obtain ⟨τ, ⟨hτ, hτq⟩, hmax⟩ := hA.exists_isGreatest ⟨δ, ⟨le_rfl, hδℓ.le⟩, by
    rw [(Exponential.geodesic_eq_exp p u δ).2 (hJ ▸ mem_univ _), smul_inv_smul₀ hδ.ne', hwq]⟩
  have hτℓ : τ = ℓ := by
    by_contra hne
    have hlt : τ < ℓ := lt_of_le_of_ne hτ.2 hne
    obtain ⟨δ', w', hδ', hδ'lt, hw', hw'd, -, hm'⟩ := nearest (I := I)
      (maximalGeodesic I M p u τ) q (dist_pos.1 (by rw [hτq]; linarith))
    rw [hτq] at hδ'lt hm'
    have hd := dist_triangle p (riemannianExp I M (maximalGeodesic I M p u τ) w') q
    have h := no_corner hu hJ rfl (hδ.trans_le hτ.1) hδ' hw' hw'd (by linarith)
    rw [h] at hm'
    have := hmax (show τ + δ' ∈ _ from ⟨⟨by linarith [hτ.1], by linarith⟩, by rw [hm']; ring⟩)
    linarith
  rw [hτℓ, sub_self, dist_eq_zero] at hτq
  refine ⟨ℓ • u, ?_, ?_⟩
  · rw [← (Exponential.geodesic_eq_exp p u ℓ).2 (hJ ▸ mem_univ _), hτq]
  · rw [norm_smul, hu, mul_one, Real.norm_of_nonneg dist_nonneg]

/-! ### Step 2: bounded sets -/

/-- (c) implies (d): `K` lies in the image of the compact ball `|v| ≤ R`. -/
theorem compact_of_exp {p : M} (hp : expDomain I M p = univ) {K : Set M} (hK : IsClosed K)
    (hb : Bornology.IsBounded K) : IsCompact K := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall p
  refine (isCompact_riemannianExp_image_closedBall (I := I) p (r := R)
    (hp ▸ subset_univ _)).of_isClosed_subset hK fun x hx ↦ ?_
  obtain ⟨v, hv, hvn⟩ := joined hp x
  refine ⟨v, mem_closedBall_zero_iff.2 ?_, hv⟩
  rw [hvn, dist_comm]
  exact hR hx

/-! ### Step 3: the other implications -/

/-- (d) implies (a). -/
theorem complete_of_compact (h : ∀ K : Set M, IsClosed K → Bornology.IsBounded K → IsCompact K) :
    CompleteSpace M := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx ↦ ?_
  have hb : Bornology.IsBounded (range x) := hx.isBounded_range
  obtain ⟨a, -, φ, hφ, ha⟩ := (h _ isClosed_closure hb.closure).tendsto_subseq
    fun n ↦ subset_closure (mem_range_self n)
  exact ⟨a, tendsto_nhds_of_cauchySeq_of_subseq hx hφ.tendsto_atTop ha⟩

/-- (a) implies (b), for positive times: suppose that `β` is the first time `≥ 0` at which `c_v` is
not defined. -/
theorem forward_of_complete [CompleteSpace M] (p : M) (v : TangentSpace I p) {t : ℝ} (ht : 0 ≤ t) :
    t ∈ geodesicInterval I M p v := by
  by_contra hn
  have hJo : IsOpen (geodesicInterval I M p v) := isOpen_geodesicInterval
  have hclosed : IsClosed (Ici (0 : ℝ) ∩ (geodesicInterval I M p v)ᶜ) :=
    isClosed_Ici.inter hJo.isClosed_compl
  have hbdd : BddBelow (Ici (0 : ℝ) ∩ (geodesicInterval I M p v)ᶜ) := ⟨0, fun _ h ↦ h.1⟩
  obtain ⟨hβ0, hβ⟩ := hclosed.csInf_mem ⟨t, ht, hn⟩ hbdd
  set β := sInf (Ici (0 : ℝ) ∩ (geodesicInterval I M p v)ᶜ)
  have hβpos : 0 < β := lt_of_le_of_ne hβ0 fun h0 ↦ hβ (h0 ▸ zero_mem_geodesicInterval)
  have hsub : Ico 0 β ⊆ geodesicInterval I M p v := by
    intro s hs
    by_contra hs'
    exact hs.2.not_ge (csInf_le hbdd ⟨hs.1, hs'⟩)
  -- `d(c(s), c(t)) ≤ |v| |s - t|`, so `c(t)` converges for `t → β`
  have hle : 𝓝[<] β ≤ 𝓟 (Ico 0 β) := le_principal_iff.2 (Ico_mem_nhdsLT hβpos)
  have hcauchy : Cauchy (map (maximalGeodesic I M p v) (𝓝[<] β)) :=
    (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le
      ((lipschitzOnWith_maximalGeodesic (I := I) (p := p) (v := v)).mono hsub).uniformContinuousOn
      hle
  obtain ⟨q, hq⟩ := CompleteSpace.complete hcauchy
  obtain ⟨W, hWo, hqW, ε, hε, hW, -⟩ := Exponential.uniform (I := I) q
  have hsmall : ∀ᶠ s in 𝓝[<] β, (β - s) * ‖v‖ < ε := by
    have : Tendsto (fun s : ℝ ↦ (β - s) * ‖v‖) (𝓝 β) (𝓝 ((β - β) * ‖v‖)) :=
      ((continuous_const.sub continuous_id).mul continuous_const).tendsto β
    rw [sub_self, zero_mul] at this
    exact (this.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)
  have hnear : ∀ᶠ s in 𝓝[<] β, maximalGeodesic I M p v s ∈ W := hq (hWo.mem_nhds hqW)
  obtain ⟨s, hsW, hs, hsβ⟩ := (hnear.and
    (hsmall.and (Ico_mem_nhdsLT hβpos))).exists
  -- the geodesic with the initial velocity `c'(s)` exists at the time `β - s`
  have hs' := hsub hsβ
  apply hβ
  have h := (mem_geodesicInterval_maximalGeodesic_iff hs' (s := β - s)).1
    ((Exponential.geodesic_eq_exp _ _ _).1.2 ((hW _ hsW).1 (mem_ball_zero_iff.2 (by
      rwa [norm_smul, norm_curveVelocityWithin_maximalGeodesic hs',
        Real.norm_of_nonneg (by linarith [hsβ.2])]))))
  rwa [add_sub_cancel] at h

theorem interval_univ [CompleteSpace M] (p : M) (v : TangentSpace I p) :
    geodesicInterval I M p v = univ := by
  refine eq_univ_of_forall fun t ↦ ?_
  rcases le_total 0 t with ht | ht
  · exact forward_of_complete p v ht
  · have h := (Exponential.scale p v (-1) (-t)).1.1
      (forward_of_complete p _ (neg_nonneg.2 ht))
    rwa [neg_one_mul, neg_neg] at h

/-- (a) implies (b). -/
theorem extend_of_complete [CompleteSpace M] [Nonempty M] {c : ℝ → M} {J : Set ℝ}
    (hc : IsGeodesicCurveOn I c J) (hJ : J.OrdConnected) :
    ∃ c' : ℝ → M, IsGeodesicCurveOn I c' univ ∧ EqOn c' c J := by
  have hgeo : ∀ (p : M) (v : TangentSpace I p), IsGeodesicCurveOn I (maximalGeodesic I M p v) univ :=
    fun p v ↦ interval_univ p v ▸ (Exponential.maximal_isGeodesic p v).isGeodesicCurveOn
  rcases J.eq_empty_or_nonempty with rfl | ⟨τ, hτ⟩
  · exact ⟨_, hgeo (Classical.arbitrary M) 0, eqOn_empty _ _⟩
  · refine ⟨_, (hgeo (c τ) (curveVelocityWithin I c J τ)).comp_affine 1 (-τ) uniqueDiffOn_univ
      (mapsTo_univ _ _), fun t ht ↦ ?_⟩
    rw [← hc.maximalGeodesic_sub_eq_of_isPreconnected hJ.isPreconnected hτ ht]
    simp only [comp_apply, one_mul, sub_eq_add_neg]

omit [IsRiemannianManifold I M] in
/-- (b) implies (c): the maximal geodesics are defined on `ℝ`. -/
theorem exp_of_extend (h : ∀ (c : ℝ → M) (J : Set ℝ), IsGeodesicCurveOn I c J → J.OrdConnected →
      ∃ c' : ℝ → M, IsGeodesicCurveOn I c' univ ∧ EqOn c' c J) (p : M) :
    expDomain I M p = univ := by
  refine eq_univ_of_forall fun v ↦ ?_
  have hm := Exponential.maximal_isGeodesic p v
  obtain ⟨c', hc', heq⟩ := h _ _ hm.isGeodesicCurveOn ordConnected_geodesicInterval
  have h0 : (0 : ℝ) ∈ geodesicInterval I M p v := zero_mem_geodesicInterval
  have hfrom : IsGeodesicCurveOnFrom I c' univ p v := by
    refine ⟨hc', mem_univ _, ?_⟩
    have hN := isOpen_geodesicInterval.mem_nhds h0
    have h1 := ((heq.eventuallyEq_of_mem hN).filter_mono
      (nhdsWithin_le_nhds (s := univ))).curveVelocityLiftWithin_eq (I := I) (heq h0)
    have h2 := hm.initial_eq
    rw [curveVelocityWithin_of_mem_nhds hN] at h2
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply,
      curveVelocityWithin_of_mem_nhds (γ := maximalGeodesic I M p v) univ_mem] at h1
    exact h1.trans h2
  have := (Exponential.maximal_unique isOpen_univ ordConnected_univ hfrom).1 (mem_univ 1)
  have h := (Exponential.geodesic_eq_exp p v 1).1.1 this
  rwa [one_smul] at h

/-! ### Step 4: the last claims -/

/-- Certificate of `geo.riemannian.hopf-rinow.proof`. The four conditions are equivalent; if they
hold, any two points are joined by a geodesic of the length `d(p, q)`; and a compact connected
Riemannian manifold is complete. -/
theorem main [Nonempty M] :
    [CompleteSpace M,
      ∀ (c : ℝ → M) (J : Set ℝ), IsGeodesicCurveOn I c J → J.OrdConnected →
        ∃ c' : ℝ → M, IsGeodesicCurveOn I c' univ ∧ EqOn c' c J,
      ∃ p : M, expDomain I M p = univ,
      ∀ K : Set M, IsClosed K → Bornology.IsBounded K → IsCompact K].TFAE ∧
    (CompleteSpace M → ∀ p q : M, ∃ γ : ℝ → M, IsGeodesicCurveOn I γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
      pathELength I γ 0 1 = edist p q) ∧
    (CompactSpace M → CompleteSpace M) := by
  have hda : (∀ K : Set M, IsClosed K → Bornology.IsBounded K → IsCompact K) → CompleteSpace M :=
    complete_of_compact
  refine ⟨?_, fun h p q ↦ ?_, fun h ↦ hda fun K hK _ ↦ hK.isCompact⟩
  · tfae_have 1 → 2 := fun _ _ _ hc hJ ↦ extend_of_complete hc hJ
    tfae_have 2 → 3 := fun h ↦ ⟨Classical.arbitrary M, exp_of_extend h _⟩
    tfae_have 3 → 4 := fun ⟨_, hp⟩ _ hK hb ↦ compact_of_exp hp hK hb
    tfae_have 4 → 1 := hda
    tfae_finish
  · have hp : expDomain I M p = univ :=
      exp_of_extend (fun _ _ hc hJ ↦ extend_of_complete hc hJ) p
    obtain ⟨v, hv, hvn⟩ := joined hp q
    have hJ := interval_univ (I := I) p v
    refine ⟨maximalGeodesic I M p v, ((Exponential.maximal_isGeodesic p v).isGeodesicCurveOn).mono
      (uniqueDiffOn_Icc zero_lt_one) (hJ ▸ subset_univ _), maximalGeodesic_zero p v, ?_, ?_⟩
    · rw [(Exponential.geodesic_eq_exp p v 1).2 (hJ ▸ mem_univ _), one_smul, hv]
    · rw [pathELength_maximalGeodesic (hJ ▸ mem_univ _) (hJ ▸ mem_univ _), ← ofReal_norm, hvn,
        sub_zero, ENNReal.ofReal_one, mul_one, edist_dist]

end Arche.Lessons.Riemannian.HopfRinow


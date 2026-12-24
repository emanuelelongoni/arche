import Arche.Lessons.IntegralGeometry.SharedC

/-!
# The mean shadow of a convex body (`geo.integral.cauchy-bodies`)
-/

namespace Arche.Lessons.IntegralGeometry.CauchyBodies
open Set Real MeasureTheory Metric Measure Filter CauchyMean CauchySurface SurfacePolyhedron SharedC
open scoped ENNReal RealInnerProductSpace Pointwise Topology
noncomputable section

variable {K L : Set Space} {u : Space} {r R ε : ℝ}

/-- The area `A(u)` of the shadow of `K` in the direction `u`. -/
abbrev A (K : Set Space) (u : sphere (0 : Space) 1) : ℝ := ar (shadow K u)

/-! ### Step 1: shadows between shadows -/

lemma shadow_finite (cK : IsCompact K) (hu : ‖u‖ = 1) : μHE[2] (shadow K u) ≠ ∞ := by
  rw [measure_shadow hu]
  exact (cK.image (pr u).continuous).measure_lt_top.ne

lemma shadow_mono (cL : IsCompact L) (h : K ⊆ L) (hu : ‖u‖ = 1) :
    ar (shadow K u) ≤ ar (shadow L u) :=
  ENNReal.toReal_mono (shadow_finite cL hu) (measure_mono (image_mono h))

lemma shadow_smul (hr : 0 < r) (K : Set Space) (u : Space) :
    ar (shadow (r • K) u) = r^2 * ar (shadow K u) := by
  rw [shadow,image_smul_set,ar_smul hr,shadow]

lemma shadow_vadd (a : Space) (K : Set Space) (u : Space) :
    ar (shadow (a +ᵥ K) u) = ar (shadow K u) := by
  have e : shadow (a +ᵥ K) u = (fun x => (ℝ ∙ u)ᗮ.starProjection a + x) '' shadow K u := by
    simp only [shadow,← image_vadd,image_image,vadd_eq_add,map_add]
  rw [e,ar,(isometry_add_left _).euclideanHausdorffMeasure_image,ar]

/-- The shadows of a ball of radius `r` are discs with the area `πr²`. -/
lemma shadow_ball (a : Space) (hr : 0 ≤ r) (hu : ‖u‖ = 1) :
    ar (shadow (closedBall a r) u) = π*r^2 := by
  have e : pr u '' closedBall 0 r = closedBall 0 r := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [mem_closedBall_zero_iff] at hx ⊢
      exact ((ℝ ∙ u)ᗮ.norm_orthogonalProjectionOnto_apply_le x).trans hx
    · intro hy
      refine ⟨y,?_,by simp⟩
      rw [mem_closedBall_zero_iff] at hy ⊢
      exact hy
  have h2 : Module.finrank ℝ (ℝ ∙ u)ᗮ = 2*1 := dim_plane hu
  have : Nontrivial (ℝ ∙ u)ᗮ := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [h2]; norm_num)
  have ha : closedBall a r = a +ᵥ closedBall (0 : Space) r := by simp
  rw [ha,shadow_vadd,ar,measure_shadow hu,e,InnerProductSpace.volume_closedBall_of_dim_even h2,h2]
  simp [ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal pi_pos.le]
  ring

/-- A polyhedron `Q` close to `K`, with what `geo.integral.cauchy-surface` says about it: its
shadows depend continuously on the direction, and their mean is `S(Q)/4`. -/
lemma approx (hK : Convex ℝ K) (cK : IsCompact K) (h0 : (0 : Space) ∈ interior K) (hε : 0 < ε) :
    ∃ Q : Set Space, Convex ℝ Q ∧ IsCompact Q ∧ K ⊆ Q ∧ Q ⊆ (1+ε) • K ∧ Continuous (A Q) ∧
      1/(4*π) * ∫ u, A Q u ∂area = ar (frontier Q)/4 := by
  obtain ⟨ι,_,n,c,hn,hinj,hb,hi,h1,h2⟩ := enclose hK cK h0 hε
  have hC := cauchy hn hinj hb hi
  refine ⟨poly n c,convex_poly,isCompact_of_isClosed_isBounded isClosed_poly hb,h1,h2,?_,?_⟩
  · have e : A (poly n c) = fun u : sphere (0 : Space) 1 =>
        1/2 * ∑ i, ar (face n c i) * |⟪n i,u.1⟫| := funext fun u => hC.1 u (by simp)
    rw [e]; fun_prop
  · rw [(surface_polyhedron hn hinj hb hi).2.2.2.2]; exact hC.2.2

/-- Step 1. -/
lemma between_shadows (cK : IsCompact K) (hε : 0 < ε) {Q : Set Space} (cQ : IsCompact Q)
    (h1 : K ⊆ Q) (h2 : Q ⊆ (1+ε) • K) (u : sphere (0 : Space) 1) :
    A K u ≤ A Q u ∧ A Q u ≤ (1+ε)^2 * A K u := by
  refine ⟨shadow_mono cQ h1 (by simp),?_⟩
  rw [← shadow_smul (by positivity : 0 < 1+ε)]
  exact shadow_mono (cK.smul _) h2 (by simp)

/-! ### Step 2 -/

/-- Part (a) for a body with the interior point `0`. -/
lemma continuous_centred (hK : Convex ℝ K) (cK : IsCompact K) (h0 : (0 : Space) ∈ interior K) :
    Continuous (A K) := by
  obtain ⟨R,hR⟩ := cK.isBounded.subset_closedBall 0
  have hR0 : 0 ≤ R := dist_nonneg.trans (hR (interior_subset h0))
  have hA (u) : A K u ≤ π*R^2 := by
    rw [← shadow_ball 0 hR0 (u := u) (by simp)]
    exact shadow_mono (isCompact_closedBall _ _) hR (by simp)
  refine continuous_of_uniform_approx_of_continuous fun V hV => ?_
  obtain ⟨δ,hδ,hV⟩ := Metric.mem_uniformity_dist.mp hV
  let ε := min (1/2) (δ/(3*(π*R^2)+1))
  have hp : 0 ≤ π*R^2 := by positivity
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε2 : ε*(3*(π*R^2)+1) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨Q,-,cQ,h1,h2,hc,-⟩ := approx hK cK h0 hε
  refine ⟨A Q,hc,fun u => hV ?_⟩
  obtain ⟨h3,h4⟩ := between_shadows cK hε cQ h1 h2 u
  have h5 : 0 ≤ A K u := ENNReal.toReal_nonneg
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (by linarith)]
  -- `|A_Q(u)-A(u)| ≤ 3επR²`
  have h6 : A Q u - A K u ≤ 3*ε*(π*R^2) := by
    calc _ ≤ (2*ε+ε*ε)*A K u := by linarith
      _ ≤ (3*ε)*A K u := by gcongr; nlinarith
      _ ≤ _ := by gcongr; exact hA u
  linarith

/-! ### Step 3 -/

lemma le_of_factor {a b : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ (1+ε)^2*b) : a ≤ b := by
  have hl : Tendsto (fun ε : ℝ => (1+ε)^2*b) (𝓝[>] 0) (𝓝 b) := by
    have : ContinuousAt (fun ε : ℝ => (1+ε)^2*b) 0 := by fun_prop
    simpa [ContinuousAt] using this.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  exact ge_of_tendsto hl (eventually_nhdsWithin_of_forall fun ε hε => h ε hε)

lemma integrable_sphere {f : sphere (0 : Space) 1 → ℝ} (hf : Continuous f) : Integrable f area :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Part (b) for a body with the interior point `0`. -/
lemma mean_centred (hK : Convex ℝ K) (cK : IsCompact K) (h0 : (0 : Space) ∈ interior K) :
    1/(4*π) * ∫ u, A K u ∂area = ar (frontier K)/4 := by
  have hA := integrable_sphere (continuous_centred hK cK h0)
  have hp : 0 < 1/(4*π) := by positivity
  set M := 1/(4*π) * ∫ u, A K u ∂area with hM
  have key (ε : ℝ) (hε : 0 < ε) :
      ar (frontier K) ≤ (1+ε)^2*(4*M) ∧ 4*M ≤ (1+ε)^2*ar (frontier K) := by
    obtain ⟨Q,hQ,cQ,h1,h2,hc,hm⟩ := approx hK cK h0 hε
    have hs (u) := between_shadows cK hε cQ h1 h2 u
    have hA' := integrable_sphere hc
    have e1 : M ≤ ar (frontier Q)/4 := by
      rw [← hm]
      exact mul_le_mul_of_nonneg_left (integral_mono hA hA' fun u => (hs u).1) hp.le
    have e2 : ar (frontier Q)/4 ≤ (1+ε)^2*M := by
      rw [← hm,hM,mul_left_comm,← integral_const_mul ((1+ε)^2)]
      exact mul_le_mul_of_nonneg_left (integral_mono hA' (hA.const_mul _) fun u => (hs u).2) hp.le
    have iK : (interior K).Nonempty := ⟨0,h0⟩
    have e3 := S_mono hK cK iK hQ cQ h1
    obtain ⟨d1,d2,-⟩ := isBody_smul hK cK iK (by positivity : 0 < 1+ε)
    have e4 := S_mono hQ cQ (iK.mono (interior_mono h1)) d1 d2 h2
    rw [S_smul (by positivity)] at e4
    constructor <;> linarith
  have := le_antisymm (le_of_factor fun ε hε => (key ε hε).1) (le_of_factor fun ε hε => (key ε hε).2)
  linarith

/-! ### The theorem -/

/-- Certifies `geo.integral.cauchy-bodies.proof`. Let `K` be a convex body with the surface area
`S(K) = ar (frontier K)`, and let `A K u` be the area of its shadow in the direction `u`.
(a) `A K` is continuous on the unit sphere. (b) Its mean over the sphere, which has the measure
`4π`, is `S(K)/4`. (c) Some shadow has at most, and some shadow has at least the area `S(K)/4`.
The last part is the remark: the shadows of a ball of radius `r` have the area `πr²`, and its
surface has the area `4πr²`. -/
theorem cauchy_bodies :
    (∀ K : Set Space, Convex ℝ K → IsCompact K → (interior K).Nonempty →
      Continuous (fun u : sphere (0 : Space) 1 => ar (shadow K u)) ∧
      (area.real univ = 4*π ∧
        1/(4*π) * ∫ u : sphere (0 : Space) 1, ar (shadow K u) ∂area = ar (frontier K)/4) ∧
      ∃ u v : sphere (0 : Space) 1,
        ar (shadow K u) ≤ 1/4 * ar (frontier K) ∧ 1/4 * ar (frontier K) ≤ ar (shadow K v)) ∧
    ∀ (a : Space) (r : ℝ), 0 < r →
      (∀ u : sphere (0 : Space) 1, ar (shadow (closedBall a r) u) = π*r^2) ∧
      ar (frontier (closedBall a r)) = 4*π*r^2 := by
  have ab : ∀ K : Set Space, Convex ℝ K → IsCompact K → (interior K).Nonempty →
      Continuous (A K) ∧ 1/(4*π) * ∫ u, A K u ∂area = ar (frontier K)/4 := by
    rintro K hK cK ⟨a,ha⟩
    -- move an interior point of `K` to `0`
    have h0 : (0 : Space) ∈ interior (-a +ᵥ K) := by
      rw [interior_vadd]; exact mem_vadd_set.mpr ⟨a,ha,by simp⟩
    have h1 := continuous_centred (hK.vadd (-a)) (cK.vadd (-a)) h0
    have h2 := mean_centred (hK.vadd (-a)) (cK.vadd (-a)) h0
    have e : A (-a +ᵥ K) = A K := funext fun u => shadow_vadd _ _ _
    rw [e] at h1 h2
    rw [S_vadd] at h2
    exact ⟨h1,h2⟩
  have hconst (m : ℝ) : 1/(4*π) * ∫ _ : sphere (0 : Space) 1, m ∂area = m := by
    rw [integral_const,area_univ,smul_eq_mul]
    field_simp
  refine ⟨fun K hK cK iK => ?_,fun a r hr => ⟨fun u => shadow_ball a hr.le (by simp),?_⟩⟩
  · obtain ⟨hc,hm⟩ := ab K hK cK iK
    refine ⟨hc,⟨area_univ,hm⟩,?_⟩
    have ne : (univ : Set (sphere (0 : Space) 1)).Nonempty :=
      ⟨⟨EuclideanSpace.single 0 1,by simp⟩,trivial⟩
    have hp : 0 < 1/(4*π) := by positivity
    have hi := integrable_sphere hc
    -- the smallest and the greatest value of `A`
    obtain ⟨u,-,hu⟩ := isCompact_univ.exists_isMinOn ne hc.continuousOn
    obtain ⟨v,-,hv⟩ := isCompact_univ.exists_isMaxOn ne hc.continuousOn
    refine ⟨u,v,?_,?_⟩
    · by_contra! h
      have h1 := mul_le_mul_of_nonneg_left
        (integral_mono (integrable_const (μ := area) (A K u)) hi fun w => hu (mem_univ w)) hp.le
      rw [hconst,hm] at h1
      linarith
    · by_contra! h
      have h1 := mul_le_mul_of_nonneg_left
        (integral_mono hi (integrable_const (μ := area) (A K v)) fun w => hv (mem_univ w)) hp.le
      rw [hconst,hm] at h1
      linarith
  · have h := (ab (closedBall a r) (convex_closedBall a r) (isCompact_closedBall a r)
      ⟨a,by rw [interior_closedBall a hr.ne']; exact mem_ball_self hr⟩).2
    have e : A (closedBall a r) = fun _ => π*r^2 :=
      funext fun u => shadow_ball a hr.le (by simp)
    rw [e,hconst] at h
    linarith

end
end Arche.Lessons.IntegralGeometry.CauchyBodies

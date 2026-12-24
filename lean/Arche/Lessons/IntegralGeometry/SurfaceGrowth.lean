import Arche.Lessons.IntegralGeometry.SurfaceContinuous
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic

/-!
# The surface area is the growth of the volume (`geo.integral.surface-growth`)
-/

namespace Arche.Lessons.IntegralGeometry.SurfaceGrowth
open Set Real MeasureTheory Metric Measure Filter CauchyMean CauchySurface SurfacePolyhedron SharedC
open SurfaceContinuous (B)
open scoped ENNReal RealInnerProductSpace Pointwise Topology
noncomputable section

variable {ι : Type*} {n : ι → Space} {c : ι → ℝ} {K s : Set Space} {v : Space} {d r ε : ℝ} {J : Set ℝ}

/-! ### Prisms -/

/-- The points `x+tv` with `x ∈ s` and `t ∈ J`, for a part `s` of the plane `⟨v,x⟩ = d`. The
number `t` is `⟨v,y⟩-d` for the point `y = x+tv`. -/
def prism (s : Set Space) (v : Space) (d : ℝ) (J : Set ℝ) : Set Space :=
  {y | y - (⟪v,y⟫-d) • v ∈ s ∧ ⟪v,y⟫-d ∈ J}

lemma mem_prism (hv : ‖v‖ = 1) (hs : ∀ x ∈ s, ⟪v,x⟫ = d) {y : Space} :
    y ∈ prism s v d J ↔ ∃ x ∈ s, ∃ t ∈ J, y = x + t • v := by
  constructor
  · rintro ⟨h1,h2⟩; exact ⟨_,h1,_,h2,by module⟩
  · rintro ⟨x,hx,t,ht,rfl⟩
    have e : ⟪v,x+t • v⟫-d = t := by
      rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,hs x hx]; ring
    rw [prism,mem_ofPred_eq,e]
    exact ⟨by simpa using hx,ht⟩

lemma measurableSet_prism (ms : MeasurableSet s) (mJ : MeasurableSet J) :
    MeasurableSet (prism s v d J) :=
  (ms.preimage (Continuous.measurable (by fun_prop : Continuous fun y : Space => y - (⟪v,y⟫-d) • v))).inter
    (mJ.preimage (Continuous.measurable (by fun_prop : Continuous fun y : Space => ⟪v,y⟫-d)))

/-- The volume of a prism is the area of the base times the height. -/
lemma volume_prism (hv : ‖v‖ = 1) (hs : ∀ x ∈ s, ⟪v,x⟫ = d) (ms : MeasurableSet s)
    (mJ : MeasurableSet J) : volume (prism s v d J) = μHE[2] s * volume J := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have h := EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral (0 : Space) hv0
    (measurableSet_prism (v := v) (d := d) ms mJ)
  rw [dim_space,EuclideanSpace.euclideanHausdorffMeasure_eq_volume 3] at h
  have e (x : ℝ) : μHE[2] (prism s v d J ∩ AffineSubspace.mk' (x • v +ᵥ (0:Space)) (ℝ ∙ v)ᗮ) =
      ((fun x => x-d) ⁻¹' J).indicator (fun _ => μHE[2] s) x := by
    have hm (y : Space) : y ∈ (AffineSubspace.mk' (x • v +ᵥ (0:Space)) (ℝ ∙ v)ᗮ : Set Space) ↔
        ⟪v,y⟫ = x := by
      rw [SetLike.mem_coe,AffineSubspace.mem_mk',Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp only [vadd_eq_add,add_zero,vsub_eq_sub,inner_sub_right,real_inner_smul_right,
        real_inner_self_eq_norm_sq,hv]
      constructor <;> intro h <;> linarith
    by_cases hx : x-d ∈ J
    · rw [indicator_of_mem (show x ∈ (fun x => x-d) ⁻¹' J from hx),
        ← (isometry_add_right ((x-d) • v)).euclideanHausdorffMeasure_image s]
      congr 1; ext y
      rw [mem_inter_iff,hm,mem_prism hv hs]
      constructor
      · rintro ⟨⟨z,hz,t,-,rfl⟩,h⟩
        rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,hs z hz] at h
        exact ⟨z,hz,by rw [← h]; simp⟩
      · rintro ⟨z,hz,rfl⟩
        refine ⟨⟨z,hz,_,hx,rfl⟩,?_⟩
        simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv,hs z hz]
        ring
    · rw [indicator_of_notMem (show x ∉ (fun x => x-d) ⁻¹' J from hx)]
      convert measure_empty (μ := μHE[2])
      rw [eq_empty_iff_forall_notMem]
      rintro y ⟨hy,h⟩
      rw [hm] at h
      exact hx (h ▸ hy.2)
  simp only [show 3-1 = 2 from rfl,e] at h
  rw [h,lintegral_indicator_const (mJ.preimage (by fun_prop)),
    (measurePreserving_sub_right volume d).measure_preimage mJ.nullMeasurableSet,
    show ‖v‖ₑ = 1 by rw [← ofReal_norm,hv,ENNReal.ofReal_one],one_mul]

/-! ### Step 1: prisms outside -/

/-- `V(Q)+r S(Q) ≤ V(Q+rB)` for a polyhedron `Q`. -/
lemma outside [Fintype ι] (hn : ∀ i, ‖n i‖ = 1) (hinj : Function.Injective fun i => (n i,c i))
    (hb : Bornology.IsBounded (poly n c)) (hi : (interior (poly n c)).Nonempty) (hr : 0 < r) :
    volume.real (poly n c) + r * ar (frontier (poly n c)) ≤ volume.real (poly n c + r • B) := by
  have cQ : IsCompact (poly n c) := isCompact_of_isClosed_isBounded isClosed_poly hb
  let G : ι → Set Space := fun i => prism (face n c i) (n i) (c i) (Ioc 0 r)
  have hF (i) : ∀ x ∈ face n c i, ⟪n i,x⟫ = c i := fun x hx => hx.2
  have mF (i) : MeasurableSet (face n c i) := (isCompact_face hb i).measurableSet
  have mG (i) : MeasurableSet (G i) := measurableSet_prism (mF i) measurableSet_Ioc
  have vG (i) : volume (G i) = μHE[2] (face n c i) * ENNReal.ofReal r := by
    simp only [G]; rw [volume_prism (hn i) (hF i) (mF i) measurableSet_Ioc,Real.volume_Ioc,sub_zero]
  -- `x` is the point of `Q` nearest to `x+tnᵢ`
  have near {i} {x : Space} (hx : x ∈ face n c i) {t : ℝ} (ht : 0 < t) :
      x ∈ poly n c ∧ Convex.Separation.Best (poly n c) (x+t • n i) x := by
    refine ⟨hx.1,((Convex.Separation.nearest isClosed_poly ⟨x,hx.1⟩ convex_poly _).2 x hx.1).mpr
      fun y hy => ?_⟩
    rw [add_sub_cancel_left,real_inner_smul_left,inner_sub_right,hx.2]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (by linarith [hy i])
  have dG : Pairwise (Function.onFun (AEDisjoint volume) G) := by
    intro i j hij
    obtain ⟨y₀,hy₀⟩ := hi
    have h0 : volume (prism (face n c i ∩ face n c j) (n i) (c i) (Ioc 0 r)) = 0 := by
      rw [volume_prism (hn i) (fun x (hx : x ∈ face n c i ∩ face n c j) => hx.1.2) ((mF i).inter (mF j)) measurableSet_Ioc,
        edge hn hinj (strict hn hy₀) hij,zero_mul]
    refine measure_mono_null ?_ h0
    rintro y ⟨h1,h2⟩
    obtain ⟨x,hx,t,ht,e⟩ := (mem_prism (hn i) (hF i)).mp h1
    obtain ⟨x',hx',t',ht',e'⟩ := (mem_prism (hn j) (hF j)).mp h2
    have h3 := near hx ht.1
    have h4 := near hx' ht'.1
    rw [← e] at h3; rw [← e'] at h4
    obtain rfl := (Convex.Separation.nearest isClosed_poly ⟨x,hx.1⟩ convex_poly y).1.unique h3 h4
    exact (mem_prism (hn i) fun x (hx : x ∈ face n c i ∩ face n c j) => hx.1.2).mpr ⟨x,⟨hx,hx'⟩,t,ht,e⟩
  have dQ : Disjoint (poly n c) (⋃ i, G i) := by
    rw [disjoint_iUnion_right]
    intro i
    refine Set.disjoint_left.mpr fun y hy h => ?_
    have := h.2.1; linarith [hy i]
  have hsub : poly n c ∪ ⋃ i, G i ⊆ poly n c + r • B := by
    refine union_subset (fun x hx => mem_add.mpr ⟨x,hx,0,?_,add_zero x⟩) (iUnion_subset fun i y hy => ?_)
    · exact mem_smul_set.mpr ⟨0,by simp,smul_zero _⟩
    · obtain ⟨x,hx,t,ht,rfl⟩ := (mem_prism (hn i) (hF i)).mp hy
      refine add_mem_add hx.1 ?_
      rw [smul_unitClosedBall,mem_closedBall_zero_iff,norm_smul,hn,mul_one,norm_of_nonneg ht.1.le,
        norm_of_nonneg hr.le]
      exact ht.2
  have key : volume (poly n c) + ENNReal.ofReal r * μHE[2] (frontier (poly n c)) ≤
      volume (poly n c + r • B) := by
    refine le_trans (le_of_eq ?_) (measure_mono hsub)
    rw [measure_union dQ (MeasurableSet.iUnion mG),
      measure_iUnion₀ dG fun i => (mG i).nullMeasurableSet,tsum_fintype,
      (surface_polyhedron hn hinj hb hi).2.2.1,mul_comm,Finset.sum_mul]
    simp_rw [vG]
  have hfin : volume (poly n c + r • B) ≠ ∞ :=
    (cQ.add ((isCompact_closedBall _ _).smul r)).measure_lt_top.ne
  have h := ENNReal.toReal_mono hfin key
  rwa [ENNReal.toReal_add cQ.measure_lt_top.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (surface_polyhedron hn hinj hb hi).2.2.2.1),ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le] at h

/-! ### Step 2: prisms inside -/

/-- `Q₋ᵣ`: the points `x` with `x+rB ⊆ Q`. -/
def inner (Q : Set Space) (r : ℝ) : Set Space := {x | {x} + r • B ⊆ Q}

lemma inner_subset (Q : Set Space) (r : ℝ) : inner Q r ⊆ Q := fun x hx =>
  hx (mem_add.mpr ⟨x,rfl,0,mem_smul_set.mpr ⟨0,by simp,smul_zero _⟩,add_zero x⟩)

/-- `V(Q)-V(Q₋ᵣ) ≤ r S(Q)` for a polyhedron `Q`. -/
lemma inside [Fintype ι] (hn : ∀ i, ‖n i‖ = 1) (hinj : Function.Injective fun i => (n i,c i))
    (hb : Bornology.IsBounded (poly n c)) (hi : (interior (poly n c)).Nonempty) (hr : 0 < r) :
    volume.real (poly n c) ≤ volume.real (inner (poly n c) r) + r * ar (frontier (poly n c)) := by
  have cQ : IsCompact (poly n c) := isCompact_of_isClosed_isBounded isClosed_poly hb
  have hF (i) : ∀ x ∈ face n c i, ⟪n i,x⟫ = c i := fun x hx => hx.2
  have mF (i) : MeasurableSet (face n c i) := (isCompact_face hb i).measurableSet
  let G : ι → Set Space := fun i => prism (face n c i) (n i) (c i) (Ioc (-r) 0)
  have vG (i) : volume (G i) = μHE[2] (face n c i) * ENNReal.ofReal r := by
    simp only [G]
    rw [volume_prism (hn i) (hF i) (mF i) measurableSet_Ioc,Real.volume_Ioc,sub_neg_eq_add,zero_add]
  have hsub : poly n c ⊆ inner (poly n c) r ∪ ⋃ i, G i := by
    intro x hx
    by_cases hxr : x ∈ inner (poly n c) r
    · exact .inl hxr
    refine .inr ?_
    -- the ball around `x` with a radius `s` that is at most every distance `cᵢ-⟨nᵢ,x⟩` lies in `Q`
    have hball {s : ℝ} (hs : ∀ i, s ≤ c i-⟪n i,x⟫) {z : Space} (hz : ‖z‖ ≤ s) : x+z ∈ poly n c := by
      intro i
      have := real_inner_le_norm (n i) z
      rw [hn,one_mul] at this
      rw [inner_add_right]; linarith [hs i]
    have hlt : ∃ i, c i-⟪n i,x⟫ < r := by
      by_contra! hc
      refine hxr ?_
      rintro _ ⟨_,rfl,z,hz,rfl⟩
      rw [smul_unitClosedBall,mem_closedBall_zero_iff,norm_of_nonneg hr.le] at hz
      exact hball hc hz
    obtain ⟨j,hj⟩ := hlt
    have : Nonempty ι := ⟨j⟩
    obtain ⟨i,hmin⟩ := Finite.exists_min fun i => c i-⟪n i,x⟫
    have hsr := (hmin j).trans_lt hj
    have hs0 : 0 ≤ c i-⟪n i,x⟫ := by linarith [hx i]
    refine mem_iUnion.mpr ⟨i,(mem_prism (hn i) (hF i)).mpr
      ⟨x+(c i-⟪n i,x⟫) • n i,⟨hball hmin ?_,?_⟩,-(c i-⟪n i,x⟫),⟨by linarith,by linarith⟩,by module⟩⟩
    · rw [norm_smul,hn,mul_one,norm_of_nonneg hs0]
    · rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hn]; ring
  have fS := (surface_polyhedron hn hinj hb hi).2.2.2.1
  have fI : volume (inner (poly n c) r) ≠ ∞ :=
    ((measure_mono (inner_subset _ r)).trans_lt cQ.measure_lt_top).ne
  have key : volume (poly n c) ≤
      volume (inner (poly n c) r) + ENNReal.ofReal r * μHE[2] (frontier (poly n c)) := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine add_le_add_right ((measure_iUnion_fintype_le _ _).trans (le_of_eq ?_)) _
    rw [(surface_polyhedron hn hinj hb hi).2.2.1,mul_comm,Finset.sum_mul]
    simp_rw [vG]
  have h := ENNReal.toReal_mono (by finiteness) key
  rwa [ENNReal.toReal_add fI (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le] at h

/-! ### Step 3 -/

/-- An inequality with a parameter `ε > 0` passes to the limit `ε → 0`. -/
lemma le_of_all {a : ℝ} {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h : ∀ ε : ℝ, 0 < ε → a ≤ f ε) :
    a ≤ f 0 :=
  ge_of_tendsto (hf.mono_left nhdsWithin_le_nhds : Tendsto f (𝓝[>] 0) _)
    (eventually_nhdsWithin_of_forall fun ε hε => h ε hε)

lemma compact_ball (r : ℝ) : IsCompact (r • B) := (isCompact_closedBall (0:Space) 1).smul r

lemma convex_ball' (r : ℝ) : Convex ℝ (r • B) := (convex_closedBall (0:Space) 1).smul r

lemma subset_add_ball (K : Set Space) (r : ℝ) : K ⊆ K + r • B := fun x hx =>
  mem_add.mpr ⟨x,hx,0,mem_smul_set.mpr ⟨0,by simp,smul_zero _⟩,add_zero x⟩

/-- A smaller multiple of the ball lies in a greater one. -/
lemma ball_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : s • B ⊆ t • B := by
  rw [smul_unitClosedBall,smul_unitClosedBall,norm_of_nonneg hs,norm_of_nonneg (hs.trans h)]
  exact closedBall_subset_closedBall h

/-- Part (a) for a body with the interior point `0`. -/
lemma growth_centred (hK : Convex ℝ K) (cK : IsCompact K) (h0 : (0 : Space) ∈ interior K)
    (hr : 0 < r) :
    r * ar (frontier K) ≤ volume.real (K + r • B) - volume.real K ∧
    volume.real (K + r • B) - volume.real K ≤ r * ar (frontier (K + r • B)) := by
  have iK : (interior K).Nonempty := ⟨0,h0⟩
  have hL : Convex ℝ (K + r • B) := hK.add (convex_ball' r)
  have cL : IsCompact (K + r • B) := cK.add (compact_ball r)
  have hKL := subset_add_ball K r
  have h0L : (0 : Space) ∈ interior (K + r • B) := interior_mono hKL h0
  obtain ⟨ϱ,hϱ,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hB' : ϱ • B ⊆ K := by simpa [smul_unitClosedBall,abs_of_pos hϱ] using hB
  constructor
  · -- the first inequality, with a polyhedron around `K`
    have key (ε : ℝ) (hε : 0 < ε) :
        r * ar (frontier K) ≤ (1+ε)^3 * volume.real (K + r • B) - volume.real K := by
      obtain ⟨ι,_,n,c,hn,hinj,hb,hi,h1,h2⟩ := enclose hK cK h0 hε
      have cQ : IsCompact (poly n c) := isCompact_of_isClosed_isBounded isClosed_poly hb
      have e0 : 0 < 1+ε := by positivity
      have h3 : poly n c + r • B ⊆ (1+ε) • (K + r • B) := by
        rw [smul_add,smul_smul]
        exact add_subset_add h2 (ball_mono hr.le (by nlinarith))
      have h4 := outside hn hinj hb hi hr
      have h5 := measureReal_mono (μ := volume) h3 (cL.smul (1+ε)).measure_lt_top.ne
      rw [volume_smul e0.le] at h5
      have h6 := measureReal_mono (μ := volume) h1 cQ.measure_lt_top.ne
      have h7 := mul_le_mul_of_nonneg_left (S_mono hK cK iK convex_poly cQ h1) hr.le
      linarith
    simpa using le_of_all (f := fun ε => (1+ε)^3 * volume.real (K + r • B) - volume.real K)
      (by fun_prop) key
  · -- the second inequality, with a polyhedron around `L = K+rB`
    have key (ε : ℝ) (hε : 0 < ε) : volume.real (K + r • B) ≤
        (1+ε+ε*r/ϱ)^3 * volume.real K + r*((1+ε)^2 * ar (frontier (K + r • B))) := by
      obtain ⟨ι,_,n,c,hn,hinj,hb,hi,h1,h2⟩ := enclose hL cL h0L hε
      have cQ : IsCompact (poly n c) := isCompact_of_isClosed_isBounded isClosed_poly hb
      have e0 : 0 < 1+ε := by positivity
      have hμ : 0 ≤ ε*r/ϱ := by positivity
      have h3 : inner (poly n c) r ⊆ (1+ε+ε*r/ϱ) • K := by
        intro x hx
        have h4 : {x} + r • B ⊆ ((1+ε) • K + (ε*r) • B) + r • B := by
          refine hx.trans (h2.trans (le_of_eq ?_))
          rw [smul_add,smul_smul,add_assoc,← (convex_closedBall (0:Space) 1).add_smul (by positivity) hr.le]
          congr 2; ring
        have h5 := SurfaceContinuous.cancel ((cK.smul (1+ε)).add (compact_ball (ε*r))).isClosed
          ((hK.smul (1+ε)).add (convex_ball' (ε*r))) (compact_ball r).isBounded
          ⟨_,smul_mem_smul_set (mem_closedBall_self zero_le_one)⟩ h4 (mem_singleton x)
        rw [hK.add_smul e0.le hμ]
        refine add_subset_add_left ?_ h5
        rw [show ε*r = (ε*r/ϱ)*ϱ by field_simp,mul_smul]
        exact (smul_set_mono hB').trans (le_of_eq (by field_simp))
      have h4 := inside hn hinj hb hi hr
      have h5 := measureReal_mono (μ := volume) h3 (cK.smul _).measure_lt_top.ne
      rw [volume_smul (by positivity)] at h5
      have h6 := measureReal_mono (μ := volume) h1 cQ.measure_lt_top.ne
      have h7 := S_mono convex_poly cQ hi (hL.smul (1+ε)) (cL.smul (1+ε)) h2
      rw [S_smul e0] at h7
      have h8 := mul_le_mul_of_nonneg_left h7 hr.le
      linarith
    have h := le_of_all (f := fun ε => (1+ε+ε*r/ϱ)^3 * volume.real K +
      r*((1+ε)^2 * ar (frontier (K + r • B)))) (by fun_prop) key
    simp only [add_zero,zero_mul,zero_div,one_pow,one_mul] at h
    linarith

/-! ### Step 4 -/

/-- Part (b) for a body with the interior point `0`. -/
lemma derivative_centred (hK : Convex ℝ K) (cK : IsCompact K) (h0 : (0 : Space) ∈ interior K) :
    Tendsto (fun r => (volume.real (K + r • B) - volume.real K)/r) (𝓝[>] 0)
      (𝓝 (ar (frontier K))) := by
  have iK : (interior K).Nonempty := ⟨0,h0⟩
  obtain ⟨ϱ,hϱ,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hB' : ϱ • B ⊆ K := by simpa [smul_unitClosedBall,abs_of_pos hϱ] using hB
  have up : Tendsto (fun r : ℝ => (1+r/ϱ)^2 * ar (frontier K)) (𝓝[>] 0) (𝓝 (ar (frontier K))) := by
    have : ContinuousAt (fun r : ℝ => (1+r/ϱ)^2 * ar (frontier K)) 0 := by fun_prop
    simpa [ContinuousAt] using this.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
  · refine eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => ?_
    rw [le_div_iff₀ hr,mul_comm]
    exact (growth_centred hK cK h0 hr).1
  · refine eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => ?_
    have h1 : K + r • B ⊆ (1+r/ϱ) • K := by
      rw [hK.add_smul zero_le_one (by positivity),one_smul]
      refine add_subset_add_left ?_
      rw [show r = (r/ϱ)*ϱ by field_simp,mul_smul]
      exact (smul_set_mono hB').trans (le_of_eq (by field_simp))
    have h2 := S_mono (hK.add (convex_ball' r)) (cK.add (compact_ball r))
      (iK.mono (interior_mono (subset_add_ball K r))) (hK.smul _) (cK.smul _) h1
    rw [S_smul (by positivity)] at h2
    rw [div_le_iff₀ hr,mul_comm _ r]
    exact (growth_centred hK cK h0 hr).2.trans (mul_le_mul_of_nonneg_left h2 hr.le)

/-! ### Step 5 -/

lemma volume_ball3 (a : Space) (hr : 0 ≤ r) : volume.real (closedBall a r) = 4*π/3*r^3 := by
  rw [measureReal_def,addHaar_closedBall_eq_addHaar_ball,EuclideanSpace.volume_ball_fin_three,
    ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The isoperimetric inequality from the derivative and the inequality of Brunn and Minkowski. -/
lemma isoperimetric (cK : IsCompact K) (nK : K.Nonempty) {S : ℝ}
    (hS : Tendsto (fun r => (volume.real (K + r • B) - volume.real K)/r) (𝓝[>] 0) (𝓝 S)) :
    36*π*volume.real K^2 ≤ S^3 := by
  let v := volume.real K ^ (3:ℝ)⁻¹
  let b := (4*π/3) ^ (3:ℝ)⁻¹
  have cube {x : ℝ} (hx : 0 ≤ x) : (x ^ (3:ℝ)⁻¹)^3 = x := by
    have := rpow_inv_natCast_pow hx (n := 3) (by norm_num); simpa using this
  have hv : 0 ≤ v := by positivity
  have hb : 0 ≤ b := by positivity
  have hv3 : v^3 = volume.real K := cube measureReal_nonneg
  have hb3 : b^3 = 4*π/3 := cube (by positivity)
  have key : 3*v^2*b ≤ S := by
    refine ge_of_tendsto hS (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => ?_)
    have h := TauCeti.volume_real_rpow_add_volume_real_rpow_le (A := K) (B := r • B)
      (by rw [dim_space]; norm_num) nK ⟨_,smul_mem_smul_set (mem_closedBall_self zero_le_one)⟩
      (compact_ball r).measurableSet.nullMeasurableSet (cK.add (compact_ball r)).measure_lt_top.ne
    rw [dim_space,volume_smul hr.le,volume_ball3 _ zero_le_one,Nat.cast_ofNat,
      mul_rpow (by positivity) (by positivity),one_pow,mul_one] at h
    have e : (r^3 : ℝ) ^ (3:ℝ)⁻¹ = r := by
      have := pow_rpow_inv_natCast hr.le (n := 3) (by norm_num); simpa using this
    rw [e] at h
    change v + r*b ≤ _ at h
    have h2 := pow_le_pow_left₀ (by positivity) h 3
    rw [cube measureReal_nonneg] at h2
    rw [le_div_iff₀ hr,← hv3]
    have : 0 ≤ 3*v*(r*b)^2+(r*b)^3 := by positivity
    linarith [show (v+r*b)^3 = v^3+3*v^2*b*r+(3*v*(r*b)^2+(r*b)^3) by ring]
  calc 36*π*volume.real K^2 = (3*v^2*b)^3 := by rw [← hv3]; linear_combination -27*v^6*hb3
    _ ≤ S^3 := pow_le_pow_left₀ (by positivity) key 3

/-- Certifies `geo.integral.surface-growth.proof`. Let `K` be a convex body, `B` the closed unit
ball, `V` Lebesgue measure and `S(K) = ar (frontier K)` the area of the border. For `r > 0` the set
`K+rB` consists of the points with a distance of at most `r` from `K`.
(a) `r S(K) ≤ V(K+rB)-V(K) ≤ r S(K+rB)`. (b) `S(K)` is the limit of `(V(K+rB)-V(K))/r` for `r ↓ 0`.
(c) `S(K)³ ≥ 36π V(K)²`, with equality for balls. -/
theorem surface_growth (hK : Convex ℝ K) (cK : IsCompact K) (iK : (interior K).Nonempty) :
    (∀ r : ℝ, 0 < r → K + r • B = {x | infDist x K ≤ r}) ∧
    (∀ r : ℝ, 0 < r → r * ar (frontier K) ≤ volume.real (K + r • B) - volume.real K ∧
      volume.real (K + r • B) - volume.real K ≤ r * ar (frontier (K + r • B))) ∧
    Tendsto (fun r => (volume.real (K + r • B) - volume.real K)/r) (𝓝[>] 0)
      (𝓝 (ar (frontier K))) ∧
    36*π*volume.real K^2 ≤ ar (frontier K)^3 ∧
    ∀ (a : Space) (R : ℝ), 0 < R → K = closedBall a R → ar (frontier K)^3 = 36*π*volume.real K^2 := by
  have nK := iK.mono interior_subset
  obtain ⟨p,hp⟩ := id iK
  -- move an interior point of `K` to `0`
  have h0 : (0 : Space) ∈ interior (-p +ᵥ K) := by
    rw [interior_vadd]; exact mem_vadd_set.mpr ⟨p,hp,by simp⟩
  have ha (r : ℝ) (hr : 0 < r) := growth_centred (hK.vadd (-p)) (cK.vadd (-p)) h0 hr
  have hd := derivative_centred (hK.vadd (-p)) (cK.vadd (-p)) h0
  simp only [vadd_add_assoc,S_vadd,volume_vadd] at ha hd
  refine ⟨fun r hr => ?_,ha,hd,isoperimetric cK nK hd,?_⟩
  · rw [smul_unitClosedBall,norm_of_nonneg hr.le,cK.add_closedBall_zero hr.le]
    ext x
    rw [mem_cthickening_iff,mem_ofPred_eq,infDist,ENNReal.le_ofReal_iff_toReal_le
      (infEDist_ne_top nK) hr.le]
  · rintro a R hR rfl
    -- the volume of the thickened ball gives `S = 4πR²`
    have h1 : Tendsto (fun r => (volume.real (closedBall a R + r • B) - volume.real (closedBall a R))/r)
        (𝓝[>] 0) (𝓝 (4*π*R^2)) := by
      have h2 : Tendsto (fun r : ℝ => 4*π/3*(3*R^2+3*R*r+r^2)) (𝓝[>] 0) (𝓝 (4*π*R^2)) := by
        have h3 : ContinuousAt (fun r : ℝ => 4*π/3*(3*R^2+3*R*r+r^2)) 0 := by fun_prop
        have h4 : 4*π/3*(3*R^2+3*R*0+0^2) = 4*π*R^2 := by ring
        rw [ContinuousAt,h4] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      refine h2.congr' (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => ?_)
      beta_reduce
      rw [smul_unitClosedBall,norm_of_nonneg hr.le,closedBall_add_closedBall hR.le hr.le,add_zero,
        volume_ball3 _ hR.le,volume_ball3 _ (by positivity)]
      field_simp
      ring
    rw [tendsto_nhds_unique hd h1,volume_ball3 _ hR.le]
    ring

end
end Arche.Lessons.IntegralGeometry.SurfaceGrowth

import Arche.Lessons.IntegralGeometry.SurfacePolyhedron
import Arche.Lessons.Convex.Separation

/-!
# A convex body inside another set has the smaller surface (`geo.integral.nested`)
-/

namespace Arche.Lessons.IntegralGeometry.Nested
open Set Real MeasureTheory Metric Measure CauchyMean CauchySurface SurfacePolyhedron
open Convex.Separation
open scoped ENNReal RealInnerProductSpace NNReal Topology
noncomputable section

variable {K L : Set Space}

/-- The nearest point of a nonempty closed convex set. -/
def near (hc : IsClosed K) (hn : K.Nonempty) (cv : Convex ℝ K) (x : Space) : Space :=
  ((nearest hc hn cv x).1).choose

/-- The nearest point `p` is the only point of `K` with `⟨x-p,y-p⟩ ≤ 0` for all `y ∈ K`. -/
lemma near_iff (hc : IsClosed K) (hn : K.Nonempty) (cv : Convex ℝ K) (x p : Space) :
    near hc hn cv x = p ↔ p ∈ K ∧ ∀ y ∈ K, ⟪x-p,y-p⟫ ≤ 0 := by
  have h := (nearest hc hn cv x).1.choose_spec
  constructor
  · rintro rfl
    exact ⟨h.1.1,((nearest hc hn cv x).2 _ h.1.1).mp h.1.2⟩
  · rintro ⟨hp,ha⟩
    exact (h.2 p ⟨hp,((nearest hc hn cv x).2 p hp).mpr ha⟩).symm

/-- Step 1: the map to the nearest point does not increase distances. -/
lemma near_dist (hc : IsClosed K) (hn : K.Nonempty) (cv : Convex ℝ K) (x y : Space) :
    ‖near hc hn cv x - near hc hn cv y‖ ≤ ‖x-y‖ := by
  obtain ⟨hp,h1⟩ := (near_iff hc hn cv x _).mp rfl
  obtain ⟨hq,h2⟩ := (near_iff hc hn cv y _).mp rfl
  generalize near hc hn cv x = p at *
  generalize near hc hn cv y = q at *
  have h3 := h1 q hq
  have h4 := h2 p hp
  -- the sum of the two inequalities
  have h5 : ⟪(p-q)-(x-y),p-q⟫ ≤ 0 := by
    have e : ⟪(p-q)-(x-y),p-q⟫ = ⟪x-p,q-p⟫+⟪y-q,p-q⟫ := by
      rw [← neg_sub p q,inner_neg_right,← inner_neg_left,← inner_add_left]
      congr 1; abel
    linarith
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at h5
  have h6 := real_inner_le_norm (x-y) (p-q)
  by_contra! hlt
  nlinarith [norm_nonneg (x-y)]

/-- Step 2: every border point of `K` is the nearest point of a border point of `L`. -/
lemma border_covered (hc : IsClosed K) (hn : K.Nonempty) (cv : Convex ℝ K) (hL : IsCompact L)
    (hKL : K ⊆ L) : frontier K ⊆ near hc hn cv '' frontier L := by
  intro x hx
  rw [hc.frontier_eq] at hx
  obtain ⟨u,hu,h⟩ := support hc cv hx.1 hx.2
  have hp (t : ℝ) (ht : 0 ≤ t) : near hc hn cv (x+t • u) = x := by
    rw [near_iff]
    refine ⟨hx.1,fun z hz => ?_⟩
    rw [add_sub_cancel_left,real_inner_smul_left,inner_sub_right]
    exact mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr (h z hz))
  -- the greatest `t ≥ 0` with `x+tu ∈ L`
  have hcl : Topology.IsClosedEmbedding fun t : ℝ => x+t • u :=
    (Homeomorph.addLeft x).isClosedEmbedding.comp (isClosedEmbedding_smul_left hu)
  have hT : IsCompact ({t : ℝ | x+t • u ∈ L} ∩ Ici 0) :=
    (hcl.isCompact_preimage hL).inter_right isClosed_Ici
  obtain ⟨t,⟨ht,ht0⟩,hmax⟩ := hT.exists_isMaxOn ⟨0,by simpa using hKL hx.1,mem_Ici.mpr le_rfl⟩ continuousOn_id
  refine ⟨x+t • u,?_,hp t ht0⟩
  rw [hL.isClosed.frontier_eq]
  refine ⟨ht,fun hi => ?_⟩
  have hev := (show Continuous fun s : ℝ => x+s • u by fun_prop).continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hev
  have h1 : t+ε/2 ∈ {t : ℝ | x+t • u ∈ L} := hball (by
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_of_nonneg (by positivity)]; linarith)
  have h2 : t+ε/2 ≤ t := hmax ⟨h1,mem_Ici.mpr (by have := mem_Ici.mp ht0; positivity)⟩
  linarith

/-- A map that does not increase distances does not increase areas: `geo.integral.hausdorff-area`,
part (c), with `q = 1`. -/
lemma area_le {f : Space → Space} (hf : ∀ x y, ‖f x-f y‖ ≤ ‖x-y‖) (s : Set Space) :
    μHE[2] (f '' s) ≤ μHE[2] s := by
  have h : LipschitzOnWith 1 f s := LipschitzOnWith.of_dist_le_mul fun x _ y _ => by
    simpa [dist_eq_norm] using hf x y
  have h2 := h.hausdorffMeasure_image_le (d := 2) (by norm_num)
  simp only [ENNReal.coe_one,ENNReal.one_rpow,one_mul] at h2
  simp only [euclideanHausdorffMeasure_def,smul_apply,Nat.cast_ofNat]
  gcongr

/-- The inequality of step 3. -/
lemma compare (cv : Convex ℝ K) (hK : IsCompact K) (hn : K.Nonempty) (hL : IsCompact L)
    (hKL : K ⊆ L) : μHE[2] (frontier K) ≤ μHE[2] (frontier L) :=
  (measure_mono (border_covered hK.isClosed hn cv hL hKL)).trans
    (area_le (near_dist hK.isClosed hn cv) _)

/-- A bounded set lies in a cube. -/
lemma in_cube (hK : IsCompact K) : ∃ z a, 0 < a ∧ K ⊆ cube z a := by
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  refine ⟨WithLp.toLp 2 fun _ => -(|R|+1),2*(|R|+1),by positivity,fun x hx i => ?_⟩
  have h : |x i| ≤ R := (PiLp.norm_apply_le x i).trans (hR x hx)
  have h1 := abs_le.mp (h.trans ((le_abs_self R).trans (lt_add_one _).le))
  exact ⟨h1.1,by simpa using (by linarith [h1.2] : x i ≤ -(|R|+1)+2*(|R|+1))⟩

/-- A set with an interior point contains a cube. -/
lemma has_cube (hi : (interior K).Nonempty) : ∃ z a, 0 < a ∧ cube z a ⊆ K := by
  obtain ⟨z,hz⟩ := hi
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  refine ⟨z,ε/2,by positivity,fun x hx => h ?_⟩
  rw [mem_ball,EuclideanSpace.dist_eq,Real.sqrt_lt' hε,Fin.sum_univ_three]
  have hb (i) : dist (x i) (z i)^2 ≤ (ε/2)^2 := by
    rw [Real.dist_eq]
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_,?_⟩) 2 <;> linarith [(hx i).1,(hx i).2]
  nlinarith [hb 0,hb 1,hb 2]

/-- Certifies `geo.integral.nested.proof`. Let `K` be a convex body in `ℝ³`.
Its surface area is positive and finite. For every compact set `L ⊇ K` the area of the border of
`L`, which may be infinite, is at least the surface area of `K`. If `L` is a convex body too, this
is an inequality between the real numbers `S(K)` and `S(L)`. -/
theorem nested (cv : Convex ℝ K) (hK : IsCompact K) (hi : (interior K).Nonempty) :
    (∀ L : Set Space, IsCompact L → K ⊆ L → μHE[2] (frontier K) ≤ μHE[2] (frontier L)) ∧
    0 < μHE[2] (frontier K) ∧ μHE[2] (frontier K) < ∞ ∧ 0 < ar (frontier K) ∧
    ∀ L : Set Space, Convex ℝ L → IsCompact L → (interior L).Nonempty → K ⊆ L →
      ar (frontier K) ≤ ar (frontier L) := by
  have hfin {M : Set Space} (cM : Convex ℝ M) (hM : IsCompact M) (iM : (interior M).Nonempty) :
      μHE[2] (frontier M) < ∞ := by
    obtain ⟨z,a,ha,h⟩ := in_cube hM
    refine (compare cM hM (iM.mono interior_subset) (cube_compact z a) h).trans_lt ?_
    rw [(surface_cube z ha).1]; finiteness
  have hpos : 0 < μHE[2] (frontier K) := by
    obtain ⟨z,a,ha,h⟩ := has_cube hi
    refine lt_of_lt_of_le ?_ (compare (cube_convex z a) (cube_compact z a)
      ⟨_,interior_subset (cube_centre z ha)⟩ hK h)
    rw [(surface_cube z ha).1]
    have := ENNReal.ofReal_pos.mpr ha
    positivity
  have hn := hi.mono interior_subset
  refine ⟨fun L hL h => compare cv hK hn hL h,hpos,hfin cv hK hi,
    ENNReal.toReal_pos hpos.ne' (hfin cv hK hi).ne,fun L cL hL iL h => ?_⟩
  exact ENNReal.toReal_mono (hfin cL hL iL).ne (compare cv hK hn hL h)

end
end Arche.Lessons.IntegralGeometry.Nested

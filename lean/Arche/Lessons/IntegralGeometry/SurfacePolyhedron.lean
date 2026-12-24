import Arche.Lessons.IntegralGeometry.CauchySurface

/-!
# The surface area of a polyhedron and of a cube (`geo.integral.surface`)
-/

namespace Arche.Lessons.IntegralGeometry.SurfacePolyhedron
open Set Real MeasureTheory Metric Measure CauchyMean CauchySurface
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {ι : Type*} {n : ι → Space} {c : ι → ℝ}

/-- A point with strict inequalities is an interior point. -/
lemma interior_of_strict [Finite ι] {x : Space} (hx : ∀ i, ⟪n i,x⟫ < c i) :
    x ∈ interior (poly n c) := by
  have ho : IsOpen {y : Space | ∀ i, ⟪n i,y⟫ < c i} := by
    have : {y : Space | ∀ i, ⟪n i,y⟫ < c i} = ⋂ i, {y | ⟪n i,y⟫ < c i} := by ext; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hs : {y : Space | ∀ i, ⟪n i,y⟫ < c i} ⊆ poly n c := fun y hy i => (hy i).le
  exact interior_maximal hs ho hx

/-- The border of a polyhedron is the union of its faces. -/
lemma frontier_poly [Finite ι] (hn : ∀ i, ‖n i‖ = 1) :
    frontier (poly n c) = ⋃ i, face n c i := by
  rw [isClosed_poly.frontier_eq]
  ext x
  simp only [mem_sdiff,mem_iUnion]
  constructor
  · rintro ⟨hx,h⟩
    by_contra! hc
    exact h (interior_of_strict fun i => lt_of_le_of_ne (hx i) fun e => hc i ⟨hx,e⟩)
  · rintro ⟨i,hx,e⟩
    exact ⟨hx,fun h => (strict hn h i).ne e⟩

/-- The claim of `geo.integral.surface` about polyhedra. For a bounded polyhedron `Q` with interior
points, given by finitely many different half-spaces with unit normal vectors: the border is the
union of the faces, two faces meet in a set of area `0`, and the surface area is the finite sum of
the areas of the faces. -/
theorem surface_polyhedron [Fintype ι] (hn : ∀ i, ‖n i‖ = 1)
    (hinj : Function.Injective fun i => (n i,c i))
    (hb : Bornology.IsBounded (poly n c)) (hi : (interior (poly n c)).Nonempty) :
    frontier (poly n c) = ⋃ i, face n c i ∧
    (∀ i j, i ≠ j → μHE[2] (face n c i ∩ face n c j) = 0) ∧
    μHE[2] (frontier (poly n c)) = ∑ i, μHE[2] (face n c i) ∧
    μHE[2] (frontier (poly n c)) ≠ ∞ ∧
    ar (frontier (poly n c)) = ∑ i, ar (face n c i) := by
  obtain ⟨y,hy⟩ := hi
  have he (i j) (hij : i ≠ j) : μHE[2] (face n c i ∩ face n c j) = 0 :=
    edge hn hinj (strict hn hy) hij
  have hs : μHE[2] (frontier (poly n c)) = ∑ i, μHE[2] (face n c i) := by
    rw [frontier_poly hn,measure_iUnion₀ (fun i j hij => he i j hij)
      fun i => (isCompact_face hb i).measurableSet.nullMeasurableSet,tsum_fintype]
  refine ⟨frontier_poly hn,he,hs,?_,?_⟩
  · rw [hs]; exact ENNReal.sum_ne_top.mpr fun i _ => face_finite hn hb i
  · unfold ar
    rw [hs,ENNReal.toReal_sum fun i _ => face_finite hn hb i]

/-! ### Squares and cubes -/

/-- The square with the edge `a` and the lowest corner `z` in the plane `xᵢ = t`. -/
def square (i : Fin 3) (t : ℝ) (z : Space) (a : ℝ) : Set Space :=
  {x | x i = t ∧ ∀ j, j ≠ i → x j ∈ Icc (z j) (z j + a)}

/-- The usual area of a square, obtained from the plane by a map that keeps distances. -/
lemma measure_square (i : Fin 3) (t : ℝ) (z : Space) (a : ℝ) :
    μHE[2] (square i t z a) = ENNReal.ofReal a ^ 2 := by
  let g : EuclideanSpace ℝ (Fin 2) → Space := fun y => WithLp.toLp 2 (i.insertNth t y.ofLp)
  have hg : Isometry g := by
    refine Isometry.of_dist_eq fun x y => ?_
    rw [EuclideanSpace.dist_eq,EuclideanSpace.dist_eq,Fin.sum_univ_succAbove _ i]
    simp [g]
  have e : square i t z a =
      g '' (WithLp.ofLp ⁻¹' univ.pi fun j : Fin 2 => Icc (z (i.succAbove j)) (z (i.succAbove j) + a)) := by
    ext x
    constructor
    · rintro ⟨h1,h2⟩
      refine ⟨WithLp.toLp 2 (i.removeNth x.ofLp),fun j _ => h2 _ (i.succAbove_ne j),?_⟩
      simp only [g]
      rw [← h1,Fin.insertNth_self_removeNth]
    · rintro ⟨y,hy,rfl⟩
      refine ⟨by simp [g],fun j hj => ?_⟩
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      simpa [g] using hy k trivial
  rw [e,hg.euclideanHausdorffMeasure_image,EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,volume_pi_pi]
  simp

/-- The cube with the edge `a` and the lowest corner `z`. -/
def cube (z : Space) (a : ℝ) : Set Space := {x | ∀ i, x i ∈ Icc (z i) (z i + a)}

/-- The outer normals of a cube. -/
def cn (p : Fin 3 × Bool) : Space := if p.2 then EuclideanSpace.single p.1 1 else -EuclideanSpace.single p.1 1

/-- The numbers `cᵢ` of a cube. -/
def cc (z : Space) (a : ℝ) (p : Fin 3 × Bool) : ℝ := if p.2 then z p.1 + a else -z p.1

lemma cn_inner (p : Fin 3 × Bool) (x : Space) : ⟪cn p,x⟫ = if p.2 then x p.1 else -x p.1 := by
  obtain ⟨i,b⟩ := p
  cases b <;> simp [cn,EuclideanSpace.inner_single_left]

lemma cube_eq (z : Space) (a : ℝ) : cube z a = poly cn (cc z a) := by
  ext x
  simp only [cube,poly,mem_ofPred_eq,cn_inner,cc,Prod.forall,Bool.forall_bool,mem_Icc]
  simp

lemma cube_face {z : Space} {a : ℝ} (ha : 0 ≤ a) (p : Fin 3 × Bool) :
    face cn (cc z a) p = square p.1 (if p.2 then z p.1 + a else z p.1) z a := by
  ext x
  rw [face,← cube_eq]
  obtain ⟨i,b⟩ := p
  simp only [cube,square,mem_ofPred_eq,cn_inner,cc]
  constructor
  · rintro ⟨h,e⟩
    refine ⟨?_,fun j _ => h j⟩
    cases b <;> simpa using e
  · rintro ⟨e,h⟩
    refine ⟨fun j => ?_,by cases b <;> simpa using e⟩
    by_cases hj : j = i
    · subst hj; rw [e]; cases b <;> simp [ha]
    · exact h j hj

lemma cube_convex (z : Space) (a : ℝ) : Convex ℝ (cube z a) := by
  rw [cube_eq]; exact convex_poly

lemma cube_compact (z : Space) (a : ℝ) : IsCompact (cube z a) := by
  refine isCompact_of_isClosed_isBounded (by rw [cube_eq]; exact isClosed_poly) ?_
  refine (((isCompact_univ_pi fun i : Fin 3 => isCompact_Icc (a := z i) (b := z i + a)).image
    (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ)).isBounded).subset ?_
  exact fun x hx => ⟨x.ofLp,fun i _ => hx i,rfl⟩

/-- The centre of a cube is an interior point. -/
lemma cube_centre (z : Space) {a : ℝ} (ha : 0 < a) :
    z + WithLp.toLp 2 (fun _ => a/2) ∈ interior (cube z a) := by
  rw [cube_eq]
  refine interior_of_strict fun p => ?_
  rw [cn_inner,cc]
  split_ifs <;> simp <;> linarith

/-- The surface area of a cube with the edge `a` is `6a²`. -/
theorem surface_cube (z : Space) {a : ℝ} (ha : 0 < a) :
    μHE[2] (frontier (cube z a)) = 6 * ENNReal.ofReal a ^ 2 ∧ ar (frontier (cube z a)) = 6*a^2 := by
  have hn (p) : ‖cn p‖ = 1 := by
    unfold cn; split_ifs <;> simp
  have hinj : Function.Injective fun p => (cn p,cc z a p) := by
    intro p q h
    have h1 (x) : ⟪cn p,x⟫ = ⟪cn q,x⟫ := by rw [show cn p = cn q from congrArg Prod.fst h]
    have h2 := h1 (EuclideanSpace.single p.1 1)
    rw [cn_inner,cn_inner] at h2
    obtain ⟨i,b⟩ := p
    obtain ⟨j,d⟩ := q
    by_cases hij : j = i
    · subst hij
      cases b <;> cases d <;> simp at h2 ⊢ <;> norm_num at h2
    · cases b <;> cases d <;> simp [hij] at h2
  have hi := cube_centre z ha
  have hb := (cube_compact z a).isBounded
  rw [cube_eq] at hi hb
  have h : μHE[2] (frontier (cube z a)) = 6 * ENNReal.ofReal a ^ 2 := by
    rw [cube_eq,(surface_polyhedron hn hinj hb ⟨_,hi⟩).2.2.1]
    simp_rw [cube_face ha.le,measure_square]
    simp
  refine ⟨h,?_⟩
  rw [ar,h]
  simp [ENNReal.toReal_ofReal ha.le]

end
end Arche.Lessons.IntegralGeometry.SurfacePolyhedron

import Arche.Lessons.Polytopes.DehnSommerville

/-! Lemmas for the second half of the folder: the hull of a finite family of points, and the edges
at a vertex as pairs of vertices. -/

open Set Module
namespace Arche.Lessons.Polytopes.Shared2
open Shared TwoDescriptions Walls Faces Sections DehnSommerville

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type*} [Finite ι]

omit [FiniteDimensional ℝ E] in
lemma polytope_range (p : ι → E) : IsPolytope (convexHull ℝ (range p)) :=
  ⟨_, finite_range p, rfl⟩

omit [FiniteDimensional ℝ E] [Finite ι] in
lemma range_sub (p : ι → E) (i : ι) : p i ∈ convexHull ℝ (range p) :=
  subset_convexHull ℝ _ (mem_range_self i)

/-- If `c` has the value `M` at the points `p i` with `i ∈ S` and smaller values at the others, then
`c` is largest on the hull of all points exactly on the hull of the `p i` with `i ∈ S`. -/
lemma face_hull (p : ι → E) {S : Set ι} (ne : S.Nonempty) (c : E →ₗ[ℝ] ℝ) (M : ℝ)
    (eq : ∀ i ∈ S, c (p i) = M) (lt : ∀ i ∉ S, c (p i) < M) :
    IsFace (convexHull ℝ (range p)) (convexHull ℝ (p '' S)) := by
  let P := convexHull ℝ (range p)
  let F : Set E := {x | x ∈ P ∧ ∀ y ∈ P, c y ≤ c x}
  have le (y) (hy : y ∈ P) : c y ≤ M := by
    refine convexHull_min (?_ : range p ⊆ {x | c x ≤ M}) (convex_halfSpace_le c.isLinear M) hy
    rintro _ ⟨i, rfl⟩
    by_cases h : i ∈ S
    · exact (eq i h).le
    · exact (lt i h).le
  obtain ⟨i, hi⟩ := ne
  have sub : convexHull ℝ (p '' S) ⊆ F := by
    refine fun x hx => ⟨convexHull_mono (image_subset_range p S) hx, fun y hy => (le y hy).trans ?_⟩
    refine convexHull_min (?_ : p '' S ⊆ {x | M ≤ c x}) (convex_halfSpace_ge c.isLinear M) hx
    rintro _ ⟨i, hi, rfl⟩
    exact (eq i hi).ge
  have hF : IsFace P F := ⟨⟨p i, sub (subset_convexHull ℝ _ (mem_image_of_mem p hi))⟩, c, rfl⟩
  suffices F = convexHull ℝ (p '' S) from this ▸ hF
  refine Subset.antisymm ?_ sub
  rw [((twoDescriptions F).2 (face_polytope (polytope_range p) hF)).2]
  refine convexHull_mono fun x hx => ?_
  rw [face_vertices hF] at hx
  obtain ⟨j, rfl⟩ := extremePoints_convexHull_subset hx.1
  refine mem_image_of_mem p ?_
  by_contra no
  have := hx.2.2 (p i) (range_sub p i)
  rw [eq i hi] at this
  exact (lt j no).not_ge this

omit [FiniteDimensional ℝ E] [Finite ι] in
/-- The points with smaller values do not lie in this hull. -/
lemma mem_of_hull {p : ι → E} {S : Set ι} {c : E →ₗ[ℝ] ℝ} {M : ℝ} (eq : ∀ i ∈ S, c (p i) = M)
    (lt : ∀ i ∉ S, c (p i) < M) {j : ι} (hj : p j ∈ convexHull ℝ (p '' S)) : j ∈ S := by
  by_contra no
  refine (lt j no).not_ge (convexHull_min (?_ : p '' S ⊆ {x | M ≤ c x})
    (convex_halfSpace_ge c.isLinear M) hj)
  rintro _ ⟨i, hi, rfl⟩
  exact (eq i hi).ge

omit [FiniteDimensional ℝ E] [Finite ι] in
lemma vectorSpan_hull (S : Set E) : vectorSpan ℝ (convexHull ℝ S) = vectorSpan ℝ S := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

omit [FiniteDimensional ℝ E] [Finite ι] in
/-- The hull of `k + 1` affinely independent points has dimension `k`. -/
lemma dim_hull {p : ι → E} (S : Finset ι) (ind : AffineIndependent ℝ fun i : S => p i) {k : ℕ}
    (card : S.card = k + 1) : dim (convexHull ℝ (p '' S)) = k := by
  rw [dim, vectorSpan_hull, image_eq_range]
  exact ind.finrank_vectorSpan (by simpa using card)

omit [FiniteDimensional ℝ E] [Finite ι] in
/-- For affinely independent points there is a linear function that is `0` at the points of `S` and
smaller at the others, up to a constant. -/
lemma simplex_form {p : ι → E} (ind : AffineIndependent ℝ p) {S : Set ι} (ne : S.Nonempty) :
    ∃ (c : E →ₗ[ℝ] ℝ) (M : ℝ), (∀ i ∈ S, c (p i) = M) ∧ ∀ i ∉ S, c (p i) < M := by
  classical
  obtain ⟨o, ho⟩ := ne
  have li := (affineIndependent_iff_linearIndependent_vsub ℝ p o).mp ind
  obtain ⟨c, hc⟩ := LinearMap.exists_extend
    ((Basis.span li).constr ℝ fun i : {x // x ≠ o} => if i.1 ∈ S then (0:ℝ) else -1)
  have val (i) (h : i ≠ o) : c (p i) - c (p o) = if i ∈ S then 0 else -1 := by
    have : c (p i -ᵥ p o) = if i ∈ S then 0 else -1 := by
      have := LinearMap.congr_fun hc (Basis.span li ⟨i, h⟩)
      rw [Basis.constr_basis, LinearMap.comp_apply, Submodule.subtype_apply, Basis.span_apply] at this
      exact this
    rwa [vsub_eq_sub, map_sub] at this
  refine ⟨c, c (p o), fun i hi => ?_, fun i hi => ?_⟩
  · by_cases h : i = o
    · rw [h]
    · have := val i h
      rw [ite_eq_left hi] at this
      linarith
  · have := val i fun e => hi (e ▸ ho)
    rw [ite_eq_right hi] at this
    linarith

/-- Each nonempty set of vertices of a simplex spans a face. -/
lemma simplex_face {p : ι → E} (ind : AffineIndependent ℝ p) {S : Set ι} (ne : S.Nonempty) :
    IsFace (convexHull ℝ (range p)) (convexHull ℝ (p '' S)) := by
  obtain ⟨c, M, eq, lt⟩ := simplex_form ind ne
  exact face_hull p ne c M eq lt

omit [FiniteDimensional ℝ E] [Finite ι] in
lemma simplex_mem {p : ι → E} (ind : AffineIndependent ℝ p) {S : Set ι} (ne : S.Nonempty) {j : ι}
    (hj : p j ∈ convexHull ℝ (p '' S)) : j ∈ S := by
  obtain ⟨c, M, eq, lt⟩ := simplex_form ind ne
  exact mem_of_hull eq lt hj

/-- If each point of the family is a face, then the points are the vertices. -/
lemma extreme_range (p : ι → E) (h : ∀ i, IsFace (convexHull ℝ (range p)) {p i}) :
    (convexHull ℝ (range p)).extremePoints ℝ = range p := by
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨i, rfl⟩
  obtain ⟨v, hv, e⟩ := (face_dim_zero (polytope_range p) _).mp ⟨h i, dim_singleton (p i)⟩
  rwa [singleton_injective e]

lemma simplex_vertices {p : ι → E} (ind : AffineIndependent ℝ p) :
    (convexHull ℝ (range p)).extremePoints ℝ = range p :=
  extreme_range p fun i => by simpa using simplex_face ind (singleton_nonempty i)

lemma simplex_adj {p : ι → E} (ind : AffineIndependent ℝ p) {i j : ι} (ne : i ≠ j) :
    Adj (convexHull ℝ (range p)) (p i) (p j) := by
  refine ⟨ind.injective.ne ne, ?_⟩
  have := simplex_face ind (insert_nonempty i {j})
  rwa [image_pair, convexHull_pair] at this

variable {P : Set E}

omit [FiniteDimensional ℝ E] in
/-- A segment between two different points has dimension `1`. -/
lemma dim_segment {v w : E} (ne : v ≠ w) : dim (segment ℝ v w) = 1 := by
  rw [dim, ← convexHull_pair, vectorSpan_hull, vectorSpan_pair]
  exact finrank_span_singleton (sub_ne_zero.mpr ne)

omit [FiniteDimensional ℝ E] in
lemma edge_mem {v w : E} (h : Adj P v w) : segment ℝ v w ∈ edgesAt P v :=
  ⟨h.2, dim_segment h.1, left_mem_segment ℝ v w⟩

omit [FiniteDimensional ℝ E] in
/-- Different neighbours give different edges. -/
lemma edge_inj {v w x : E} (hw : w ∈ P.extremePoints ℝ) (a : Adj P v w) (b : Adj P v x)
    (e : segment ℝ v w = segment ℝ v x) : w = x := by
  have m : w ∈ segment ℝ v x := e ▸ right_mem_segment ℝ v w
  have := (mem_extremePoints_iff_forall_segment.mp hw).2 v (b.2.subset (left_mem_segment ℝ v x)) x
    (b.2.subset (right_mem_segment ℝ v x)) m
  exact (this.resolve_left a.1).symm

/-- The edges of a face at its vertex `v` are the segments from `v` to the neighbours in it. -/
lemma edges_ends (h : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) {F : Set E}
    (hF : IsFace P F) (vF : v ∈ F) :
    edgesAt F v = segment ℝ v '' {w | w ∈ P.extremePoints ℝ ∧ Adj P v w ∧ w ∈ F} := by
  have cv : Convex ℝ F := by
    obtain ⟨S, -, rfl⟩ := face_polytope h hF
    exact convex_convexHull ℝ S
  rw [edgesAt_face h hF]
  ext K
  constructor
  · rintro ⟨hK, sub⟩
    obtain ⟨w, hw, ne, rfl⟩ := edge_ends h hv hK
    exact ⟨w, ⟨hw, ⟨ne.symm, hK.1⟩, sub (right_mem_segment ℝ v w)⟩, rfl⟩
  · rintro ⟨w, ⟨-, a, wF⟩, rfl⟩
    exact ⟨edge_mem a, cv.segment_subset vF wF⟩

lemma card_ends (h : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) {F : Set E}
    (hF : IsFace P F) (vF : v ∈ F) :
    {w | w ∈ P.extremePoints ℝ ∧ Adj P v w ∧ w ∈ F}.ncard = (edgesAt F v).ncard := by
  rw [edges_ends h hv hF vF]
  have : InjOn (segment ℝ v) {w | w ∈ P.extremePoints ℝ ∧ Adj P v w ∧ w ∈ F} :=
    fun w hw x hx e => edge_inj hw.1 hw.2.1 hx.2.1 e
  exact this.ncard_image.symm

/-- A face through an inner point of `F` contains `F`. -/
lemma sub_of_inner (h : IsPolytope P) {F K : Set E} (hF : IsFace P F) (hK : IsFace P K)
    {x : E} (hx : x ∈ innerPart P F) (xK : x ∈ K) : F ⊆ K := by
  obtain ⟨m, a, b, eq⟩ := walls h
  have := hx.2 (F ∩ K) ((faces h a b eq).1.2.2.1 F K hF hK ⟨x, hx.1, xK⟩) inter_subset_left
    ⟨hx.1, xK⟩
  exact this ▸ inter_subset_right

end Arche.Lessons.Polytopes.Shared2

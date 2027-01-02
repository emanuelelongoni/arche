import Arche.Lessons.Next.N10Walls.Facets
import Arche.Lessons.Polytopes.Football

/-! Helpers for the certificates of geo.walls.three-counts, upper-bound and upper-bound-reached.

* `move j p`: the affine map `x ↦ j x + p` for a linear map `j`. If `j` is injective, it carries the
  faces of a polytope to the faces of the image, with their dimensions.
* `exists_center`: a polytope of the full dimension can be moved such that it contains a small ball
  around `0`.
* `edge_sum`: each edge has two ends. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.SharedB
open Polytopes Polytopes.Shared TwoDescriptions Faces Sections DehnSommerville Shared2 Football SharedA

section Move
variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
variable {j : E →ₗ[ℝ] E'} {P : Set E}

/-- The affine map `x ↦ j x + p`. -/
def move (j : E →ₗ[ℝ] E') (p : E') : E →ᵃ[ℝ] E' := j.toAffineMap + AffineMap.const ℝ E p

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
lemma move_apply (p : E') (x : E) : move j p x = j x + p := rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
lemma move_inj (inj : Function.Injective j) (p : E') : Function.Injective (move j p) :=
  fun _ _ e => inj (add_right_cancel (e : j _ + p = j _ + p))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
lemma move_polytope (h : IsPolytope P) (p : E') : IsPolytope (move j p '' P) := by
  obtain ⟨S, fin, rfl⟩ := h
  exact ⟨move j p '' S, fin.image _, AffineMap.image_convexHull _ _⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
lemma move_dim (inj : Function.Injective j) (p : E') (F : Set E) :
    dim (move j p '' F) = dim F := by
  have lin : (move j p).linear = j := by simp [move]
  rw [dim, ← AffineMap.map_vectorSpan, lin]
  exact (Submodule.equivMapOfInjective j inj _).finrank_eq.symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The faces of the image are the images of the faces. -/
lemma move_face (inj : Function.Injective j) (p : E') {G : Set E'} :
    IsFace (move j p '' P) G ↔ ∃ F, IsFace P F ∧ G = move j p '' F := by
  constructor
  · rintro ⟨ne, c, rfl⟩
    have e : {x | x ∈ move j p '' P ∧ ∀ y ∈ move j p '' P, c y ≤ c x} =
        move j p '' {x | x ∈ P ∧ ∀ y ∈ P, (c ∘ₗ j) y ≤ (c ∘ₗ j) x} := by
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, top⟩
        refine ⟨x, ⟨hx, fun y hy => ?_⟩, rfl⟩
        have := top _ (mem_image_of_mem _ hy)
        rw [move_apply, move_apply, map_add, map_add] at this
        exact le_of_add_le_add_right this
      · rintro ⟨x, ⟨hx, top⟩, rfl⟩
        refine ⟨mem_image_of_mem _ hx, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        rw [move_apply, move_apply, map_add, map_add]
        exact add_le_add (top y hy) le_rfl
    rw [e] at ne ⊢
    exact ⟨_, ⟨ne.of_image, _, rfl⟩, rfl⟩
  · rintro ⟨F, ⟨ne, c, rfl⟩, rfl⟩
    obtain ⟨g, hg⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
    have val (x : E) : (c ∘ₗ g) (move j p x) = c x + c (g p) := by
      rw [move_apply, map_add]
      change c ((g ∘ₗ j) x) + _ = _
      rw [hg]
      rfl
    refine ⟨ne.image _, c ∘ₗ g, ?_⟩
    ext z
    constructor
    · rintro ⟨x, ⟨hx, top⟩, rfl⟩
      refine ⟨mem_image_of_mem _ hx, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [val, val]
      exact add_le_add (top y hy) le_rfl
    · rintro ⟨⟨x, hx, rfl⟩, top⟩
      refine ⟨x, ⟨hx, fun y hy => ?_⟩, rfl⟩
      have := top _ (mem_image_of_mem _ hy)
      rw [val, val] at this
      exact le_of_add_le_add_right this

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
lemma move_level (inj : Function.Injective j) (p : E') (k : ℕ) :
    {G | IsFace (move j p '' P) G ∧ dim G = k} = image (move j p) '' {F | IsFace P F ∧ dim F = k} := by
  ext G
  constructor
  · rintro ⟨hG, d⟩
    obtain ⟨F, hF, rfl⟩ := (move_face inj p).mp hG
    exact ⟨F, ⟨hF, (move_dim inj p F).symm.trans d⟩, rfl⟩
  · rintro ⟨F, ⟨hF, d⟩, rfl⟩
    exact ⟨(move_face inj p).mpr ⟨F, hF, rfl⟩, (move_dim inj p F).trans d⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The numbers of faces stay the same. -/
lemma move_faceNumber (inj : Function.Injective j) (p : E') (k : ℕ) :
    faceNumber (move j p '' P) k = faceNumber P k := by
  rw [faceNumber, move_level inj p k,
    ncard_image_of_injective _ (image_injective.mpr (move_inj inj p)), faceNumber]

/-- The vertices of the image are the images of the vertices. -/
lemma move_vertices (h : IsPolytope P) (inj : Function.Injective j) (p : E') :
    (move j p '' P).extremePoints ℝ = move j p '' P.extremePoints ℝ := by
  ext z
  have h1 := face_dim_zero (move_polytope (j := j) h p) {z}
  constructor
  · intro hz
    obtain ⟨hF, -⟩ := h1.mpr ⟨z, hz, rfl⟩
    obtain ⟨F, hF, e⟩ := (move_face inj p).mp hF
    have d : dim F = 0 := by rw [← move_dim inj p, ← e, dim_singleton]
    obtain ⟨v, hv, rfl⟩ := (face_dim_zero h F).mp ⟨hF, d⟩
    rw [image_singleton] at e
    exact ⟨v, hv, (singleton_injective e).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨w, hw, e⟩ := h1.mp ⟨(move_face inj p).mpr
      ⟨{v}, singleton_face h hv, image_singleton.symm⟩, dim_singleton _⟩
    rwa [singleton_injective e]

end Move

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E}

lemma finite_vert (h : IsPolytope P) : (P.extremePoints ℝ).Finite := ((twoDescriptions P).2 h).1

lemma finite_level (h : IsPolytope P) (k : ℕ) : {F | IsFace P F ∧ dim F = k}.Finite :=
  (finite_faces h).subset fun _ t => t.1

/-- A polytope of the full dimension can be moved such that it contains a ball around `0`. -/
lemma exists_center (h : IsPolytope P) (full : dim P = finrank ℝ E) (pos : 1 ≤ finrank ℝ E) :
    ∃ p, (0 : E) ∈ interior (move LinearMap.id p '' P) := by
  obtain ⟨z, hz⟩ := Facets.inner_point h full pos
  refine ⟨-z, ?_⟩
  have e : ⇑(move (LinearMap.id : E →ₗ[ℝ] E) (-z)) = Homeomorph.addRight (-z) := rfl
  rw [e, ← Homeomorph.image_interior]
  exact ⟨z, hz, add_neg_cancel z⟩

/-- An edge has two ends. -/
lemma edge_two (h : IsPolytope P) {K : Set E} (hK : IsFace P K) (one : dim K = 1) :
    {v | v ∈ P.extremePoints ℝ ∧ v ∈ K}.ncard = 2 := by
  have pK := face_polytope h hK
  obtain ⟨v, hv, w, hw, ne⟩ := two_vertices pK (by omega)
  have seg := eq_segment pK one.le hv hw ne
  have : {v | v ∈ P.extremePoints ℝ ∧ v ∈ K} = {v, w} := by
    change P.extremePoints ℝ ∩ K = _
    rw [← face_vertices hK]
    refine Subset.antisymm ?_ (pair_subset hv hw)
    rw [seg, ← convexHull_pair]
    exact extremePoints_convexHull_subset
  rw [this, ncard_pair ne]

/-- The sum of the numbers of edges at the vertices counts each edge twice. -/
lemma edge_sum (h : IsPolytope P) :
    ∑ v ∈ (finite_vert h).toFinset, (edgesAt P v).ncard = 2 * faceNumber P 1 := by
  rw [faceNumber, ← twice (finite_vert h) (finite_level h 1) (fun v K => v ∈ K)
    fun K hK => edge_two h hK.1 hK.2]
  simp only [mem_ofPred_eq, and_assoc]
  rfl

lemma sum_const_vert (h : IsPolytope P) (m : ℕ) :
    ∑ _v ∈ (finite_vert h).toFinset, m = m * faceNumber P 0 := by
  rw [Finset.sum_const, smul_eq_mul, mul_comm, vertex_number h,
    ncard_eq_toFinset_card _ (finite_vert h)]

end Arche.Lessons.Next.N10Walls.SharedB

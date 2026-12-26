import Arche.Lessons.Polytopes.Shared2

/-! Facets and lists of inequalities without superfluous members, for the certificates of
geo.walls. The model of a polytope is the one of `Arche.Lessons.Polytopes.Shared`.

* `IsFacet P F`: `F` is a face of dimension `dim P - 1`; `facetsAt P v`: the facets through `v`.
* `Irredundant a b`: no inequality of the list is superfluous. Each polytope has such a list
  (`exists_irredundant`).
* `ends P v`: the other ends of the edges at `v`. -/

open Set Module
namespace Arche.Lessons.Next.N10Walls.SharedA
open Polytopes.Shared Polytopes.TwoDescriptions Polytopes.Faces Polytopes.Sections

/-- A face of dimension `dim P - 1`. -/
def IsFacet {E : Type*} [AddCommGroup E] [Module ℝ E] (P F : Set E) : Prop :=
  IsFace P F ∧ dim F + 1 = dim P

/-- The facets that contain `v`. -/
def facetsAt {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (v : E) : Set (Set E) :=
  {G | IsFacet P G ∧ v ∈ G}

/-- If one inequality is left out, the others describe a larger set. -/
def Irredundant {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*} (a : ι → E →ₗ[ℝ] ℝ)
    (b : ι → ℝ) : Prop :=
  ∀ i, poly a b ⊂ {x | ∀ j, j ≠ i → a j x ≤ b j}

/-- The other ends of the edges at `v`. -/
def ends {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (v : E) : Set E :=
  {w | w ∈ P.extremePoints ℝ ∧ Adj P v w}

section Algebra
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- There is a point that violates only the inequality `i`. -/
lemma Irredundant.point {ι : Type*} {a : ι → E →ₗ[ℝ] ℝ} {b : ι → ℝ} (h : Irredundant a b)
    (i : ι) : ∃ x, b i < a i x ∧ ∀ j, j ≠ i → a j x ≤ b j := by
  obtain ⟨x, hx, no⟩ := exists_of_ssubset (h i)
  refine ⟨x, ?_, hx⟩
  by_contra! le
  refine no fun j => ?_
  by_cases e : j = i
  · exact e ▸ le
  · exact hx j e

/-- A shortest list of inequalities has no superfluous member. -/
lemma exists_irredundant {P : Set E} (h : IsPolyhedron P) :
    ∃ (m : ℕ) (a : Fin m → E →ₗ[ℝ] ℝ) (b : Fin m → ℝ), P = poly a b ∧ Irredundant a b := by
  classical
  let m := Nat.find h
  obtain ⟨a, b, eq⟩ := Nat.find_spec h
  refine ⟨m, a, b, eq, fun i => ssubset_iff_subset_ne.mpr ⟨fun x hx j _ => hx j, fun same => ?_⟩⟩
  have card : Fintype.card {j : Fin m // j ≠ i} < m := by
    simpa using Fintype.card_subtype_lt (p := fun j : Fin m => j ≠ i) (x := i) (by simp)
  let e := Fintype.equivFin {j : Fin m // j ≠ i}
  refine Nat.find_min h card ⟨fun k => a (e.symm k), fun k => b (e.symm k), ?_⟩
  rw [eq, same]
  ext x
  constructor
  · exact fun hx k => hx _ (e.symm k).2
  · intro hx j hj
    have := hx (e ⟨j, hj⟩)
    simp only [Equiv.symm_apply_apply] at this
    exact this

/-- The rank of finitely many vectors is at most their number. -/
lemma rank_le {M : Type*} [AddCommGroup M] [Module ℝ M] {S : Set M} (fin : S.Finite) :
    finrank ℝ (Submodule.span ℝ S) ≤ S.ncard := by
  obtain ⟨S, rfl⟩ := fin.exists_finset_coe
  rw [ncard_coe_finset]
  exact finrank_span_finset_le_card S

lemma rank_image_le {M ι : Type*} [AddCommGroup M] [Module ℝ M] [Finite ι] (a : ι → M)
    (I : Set ι) : finrank ℝ (Submodule.span ℝ (a '' I)) ≤ I.ncard :=
  (rank_le (toFinite _)).trans (ncard_image_le (toFinite _))

/-- A polytope of the full dimension spans the space. -/
lemma span_top [FiniteDimensional ℝ E] {P : Set E} (full : dim P = finrank ℝ E) :
    vectorSpan ℝ P = ⊤ :=
  Submodule.eq_top_of_finrank_eq full

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Set E}

omit [FiniteDimensional ℝ E] in
lemma convex_polytope {P : Set E} (h : IsPolytope P) : Convex ℝ P := by
  obtain ⟨S, -, rfl⟩ := h
  exact convex_convexHull ℝ S

/-- A face `F ⊆ P` that lies in the affine subspace spanned by the face `G` lies in `G`. Two faces
with a common point that span the same subspace are equal. -/
lemma eq_of_span (h : IsPolytope P) {F G : Set E} (hF : IsFace P F) (hG : IsFace P G) {v : E}
    (vF : v ∈ F) (vG : v ∈ G) (eq : vectorSpan ℝ F = vectorSpan ℝ G) : F = G := by
  refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
  · exact mem_of_span h hG vG (hF.subset hy) (eq ▸ vsub_mem_vectorSpan ℝ hy vF)
  · exact mem_of_span h hF vF (hG.subset hy) (eq ▸ vsub_mem_vectorSpan ℝ hy vG)

/-- A face in a face of the same dimension is equal to it. -/
lemma eq_of_dim (h : IsPolytope P) {F G : Set E} (hF : IsFace P F) (hG : IsFace P G)
    (sub : F ⊆ G) (eq : dim F = dim G) : F = G := by
  obtain ⟨v, hv⟩ := hF.1
  exact eq_of_span h hF hG hv (sub hv)
    (Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ sub) eq)

lemma finite_ends (h : IsPolytope P) (v : E) : (ends P v).Finite :=
  ((twoDescriptions P).2 h).1.subset fun _ k => k.1

/-- There are as many edges at the vertex `v` of a face as other ends of them. -/
lemma ncard_ends (h : IsPolytope P) {v : E} (hv : v ∈ P.extremePoints ℝ) {F : Set E}
    (hF : IsFace P F) (vF : v ∈ F) : (ends P v ∩ F).ncard = (edgesAt F v).ncard := by
  rw [← Polytopes.Shared2.card_ends h hv hF vF]
  congr 1
  ext w
  simp only [ends, mem_inter_iff, mem_ofPred_eq, and_assoc]

/-- The other ends of the edges of a face. -/
lemma ends_face (h : IsPolytope P) {F : Set E} (hF : IsFace P F) {v : E} (vF : v ∈ F) :
    ends F v = ends P v ∩ F := by
  ext w
  simp only [ends, mem_inter_iff, mem_ofPred_eq, face_vertices hF, Adj, face_iff h hF]
  constructor
  · rintro ⟨⟨h1, h2⟩, ne, h3, -⟩
    exact ⟨⟨h1, ne, h3⟩, h2⟩
  · rintro ⟨⟨h1, ne, h3⟩, h2⟩
    exact ⟨⟨h1, h2⟩, ne, h3, (convex_polytope (face_polytope h hF)).segment_subset vF h2⟩

end Arche.Lessons.Next.N10Walls.SharedA

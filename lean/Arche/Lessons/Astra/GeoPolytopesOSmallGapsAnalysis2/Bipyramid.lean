import Arche.Lessons.Polytopes.DehnTetrahedron

namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis2.Bipyramid

open Set Module
open scoped RealInnerProductSpace
open Arche.Lessons.Polytopes.Shared
open Arche.Lessons.Polytopes.Shared2
open Arche.Lessons.Polytopes.Faces
open Arche.Lessons.Polytopes.TwoDescriptions

noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

def point (i : Fin 5) : Space :=
  WithLp.toLp 2
    ((![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 1],
      ![-1 / 3, -1 / 3, -1 / 3]] : Fin 5 → Fin 3 → ℝ) i)

def body : Set Space := convexHull ℝ (range point)

def tetraIndex (bottom : Bool) : Fin 4 → Fin 5 :=
  if bottom then ![0, 1, 2, 4] else ![0, 1, 2, 3]

private def bottom (i : Fin 6) : Bool := decide (3 ≤ i.val)

private def inTetra (i : Fin 6) : Fin 3 → Fin 4 :=
  (![![0, 1, 3], ![0, 2, 3], ![1, 2, 3],
     ![0, 1, 3], ![0, 2, 3], ![1, 2, 3]] : Fin 6 → Fin 3 → Fin 4) i

def corner (i : Fin 6) (j : Fin 3) : Fin 5 := tetraIndex (bottom i) (inTetra i j)

def indices (i : Fin 6) : Finset (Fin 5) := Finset.univ.image (corner i)

def facet (i : Fin 6) : Set Space := convexHull ℝ (point '' (indices i : Set (Fin 5)))

def normal (i : Fin 6) : Fin 3 → ℝ :=
  (![![1, 1, -1], ![1, -1, 1], ![-1, 1, 1],
     ![1, 1, -5], ![1, -5, 1], ![-5, 1, 1]] : Fin 6 → Fin 3 → ℝ) i

private def linear (u : Fin 3 → ℝ) : Space →ₗ[ℝ] ℝ :=
  (innerSL ℝ (WithLp.toLp 2 u : Space)).toLinearMap

private theorem linear_apply (u : Fin 3 → ℝ) (x : Space) :
    linear u x = u 0 * x 0 + u 1 * x 1 + u 2 * x 2 := by
  simp [linear, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private theorem tetra_dist (b : Bool) (i j : Fin 4) (h : i ≠ j) :
    dist (point (tetraIndex b i)) (point (tetraIndex b j)) = Real.sqrt 2 := by
  cases b <;> fin_cases i <;> fin_cases j <;>
    first
    | exact (h rfl).elim
    | norm_num [tetraIndex, point, EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq,
        sq_abs]

private theorem tetra_ind (b : Bool) :
    AffineIndependent ℝ (fun i : Fin 4 => point (tetraIndex b i)) :=
  Arche.Lessons.Polytopes.DehnTetrahedron.tetrahedron_independent
    (Real.sqrt_pos.2 (by norm_num)) (tetra_dist b)

private theorem body_dim : dim body = 3 := by
  rw [body, dim, vectorSpan_hull]
  apply le_antisymm
  · simpa only [finrank_euclideanSpace, Fintype.card_fin] using
      (Submodule.finrank_le (vectorSpan ℝ (range point)))
  · calc
      3 = finrank ℝ (vectorSpan ℝ (range (fun i => point (tetraIndex false i)))) :=
        ((tetra_ind false).finrank_vectorSpan (Fintype.card_fin 4)).symm
      _ ≤ _ := Submodule.finrank_mono (vectorSpan_mono ℝ (by
        rintro _ ⟨i, rfl⟩
        exact mem_range_self (tetraIndex false i)))

theorem support_values (i : Fin 6) (j : Fin 5) :
    (j ∈ indices i → linear (normal i) (point j) = 1) ∧
    (j ∉ indices i → linear (normal i) (point j) < 1) := by
  rw [linear_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [normal, point, indices, corner, tetraIndex, bottom, inTetra] <;> decide

private theorem indices_nonempty (i : Fin 6) : (indices i : Set (Fin 5)).Nonempty :=
  ⟨corner i 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

private theorem facet_face (i : Fin 6) : IsFace body (facet i) :=
  face_hull point (indices_nonempty i) (linear (normal i)) 1
    (fun j hj => (support_values i j).1 hj) (fun j hj => (support_values i j).2 hj)

private theorem corner_range (i : Fin 6) :
    point '' (indices i : Set (Fin 5)) = range (point ∘ corner i) := by
  simp [indices, Finset.coe_image, ← Set.range_comp]

private theorem inTetra_injective (i : Fin 6) : Function.Injective (inTetra i) := by decide +revert

private theorem facet_dim (i : Fin 6) : dim (facet i) = 2 := by
  rw [facet, dim, vectorSpan_hull, corner_range]
  exact ((tetra_ind (bottom i)).comp_embedding
    ⟨inTetra i, inTetra_injective i⟩).finrank_vectorSpan (Fintype.card_fin 3)

private theorem point_mem_facet (i : Fin 6) (j : Fin 5) :
    point j ∈ facet i ↔ j ∈ indices i :=
  ⟨mem_of_hull (fun k hk => (support_values i k).1 hk)
      (fun k hk => (support_values i k).2 hk),
    fun hj => subset_convexHull ℝ _ (mem_image_of_mem point hj)⟩

private def vertexNormal (i : Fin 5) : Fin 3 → ℝ :=
  (![![2, -1, -1], ![-1, 2, -1], ![-1, -1, 2],
     ![1, 1, 1], ![-1, -1, -1]] : Fin 5 → Fin 3 → ℝ) i

private theorem vertex_exposed (i j : Fin 5) (hne : j ≠ i) :
    linear (vertexNormal i) (point j) < linear (vertexNormal i) (point i) := by
  rw [linear_apply, linear_apply]
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hne rfl).elim
    | norm_num [vertexNormal, point]

private theorem vertices : body.extremePoints ℝ = range point := by
  apply extreme_range
  intro i
  simpa only [image_singleton, convexHull_singleton] using
    face_hull point (singleton_nonempty i) (linear (vertexNormal i))
      (linear (vertexNormal i) (point i)) (by simp) (fun j hj => vertex_exposed i j hj)

private theorem basis_sum : point 0 + point 1 + point 2 = point 3 := by
  ext i
  fin_cases i <;> norm_num [point]

private theorem lower_tip : point 4 = (-1 / 3 : ℝ) • point 3 := by
  ext i
  fin_cases i <;> norm_num [point]

private theorem all_facets (F : Set Space) :
    IsFace body F ∧ dim F = 2 ↔ ∃ i : Fin 6, F = facet i := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨hF, hdim⟩
    have hF' := hF
    obtain ⟨⟨x, hx⟩, c, heq⟩ := hF'
    let M := c x
    have le (i : Fin 5) : c (point i) ≤ M :=
      (heq ▸ hx).2 _ (range_sub point i)
    let s := Finset.univ.filter fun i : Fin 5 => c (point i) = M
    have mem (i : Fin 5) : i ∈ s ↔ c (point i) = M := by simp [s]
    have hull_eq : F = convexHull ℝ (point '' (s : Set (Fin 5))) := by
      conv_lhs => rw [((twoDescriptions F).2 (face_polytope (polytope_range point) hF)).2,
        face_vertices hF, vertices]
      congr 1
      ext y
      constructor
      · rintro ⟨⟨i, rfl⟩, hy⟩
        have hy' := (heq ▸ hy).2 x (hF.subset hx)
        exact ⟨i, (mem i).2 ((le i).antisymm hy'), rfl⟩
      · rintro ⟨i, hi, rfl⟩
        refine ⟨mem_range_self i, ?_⟩
        rw [heq]
        exact ⟨range_sub point i, fun y hy => ((heq ▸ hx).2 y hy).trans
          (ge_of_eq ((mem i).1 hi))⟩
    have s_ne : s.Nonempty := by
      by_contra hn
      have empty := Finset.not_nonempty_iff_eq_empty.mp hn
      rw [hull_eq, empty] at hx
      simp at hx
    have bound : 3 ≤ s.card := by
      have dim_le : dim F ≤ s.card - 1 := by
        rw [hull_eq, dim, vectorSpan_hull, ← Finset.coe_image]
        exact finrank_vectorSpan_image_finset_le ℝ point s (by
          have := s_ne.card_pos
          omega)
      omega
    have not_all : s ≠ Finset.univ := by
      intro hall
      rw [hull_eq, hall, Finset.coe_univ, Set.image_univ, ← body, body_dim] at hdim
      contradiction
    have c3 : c (point 0) + c (point 1) + c (point 2) = c (point 3) := by
      rw [← map_add, ← map_add, basis_sum]
    have c4 : c (point 4) = -(c (point 3)) / 3 := by
      rw [lower_tip, map_smul, smul_eq_mul]
      ring
    have no_both : ¬ (3 ∈ s ∧ 4 ∈ s) := by
      rintro ⟨h3, h4⟩
      have h3' := (mem 3).1 h3
      have h4' := (mem 4).1 h4
      have e0 := le 0
      have e1 := le 1
      have e2 := le 2
      apply not_all
      apply Finset.eq_univ_of_forall
      intro j
      fin_cases j <;> apply (mem _).2
      · change c (point 0) = M
        linarith
      · change c (point 1) = M
        linarith
      · change c (point 2) = M
        linarith
      · exact h3'
      · exact h4'
    have no_base : ¬ (0 ∈ s ∧ 1 ∈ s ∧ 2 ∈ s) := by
      rintro ⟨h0, h1, h2⟩
      have h0' := (mem 0).1 h0
      have h1' := (mem 1).1 h1
      have h2' := (mem 2).1 h2
      have e3 := le 3
      have e4 := le 4
      exact no_both ⟨(mem 3).2 (by linarith), (mem 4).2 (by linarith)⟩
    have classify : ∀ t : Finset (Fin 5), 3 ≤ t.card →
        ¬ (3 ∈ t ∧ 4 ∈ t) → ¬ (0 ∈ t ∧ 1 ∈ t ∧ 2 ∈ t) →
        ∃ i : Fin 6, t = indices i := by decide
    obtain ⟨i, hi⟩ := classify s bound no_both no_base
    exact ⟨i, by rw [hull_eq, hi, facet]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨facet_face i, facet_dim i⟩

private theorem facet_vertices (i : Fin 6) :
    (facet i).extremePoints ℝ = point '' (indices i : Set (Fin 5)) := by
  rw [face_vertices (facet_face i), vertices]
  ext x
  constructor
  · rintro ⟨⟨j, rfl⟩, hx⟩
    exact ⟨j, (point_mem_facet i j).1 hx, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨mem_range_self j, (point_mem_facet i j).2 hj⟩

private theorem facet_side (i : Fin 6) (u v : Fin 3) (hne : u ≠ v) :
    dist (point (corner i u)) (point (corner i v)) = Real.sqrt 2 :=
  tetra_dist (bottom i) (inTetra i u) (inTetra i v)
    (fun h => hne (inTetra_injective i h))

private theorem facet_injective : Function.Injective facet := by
  have hn : Function.Injective indices := by decide
  intro i j h
  apply hn
  ext k
  rw [← point_mem_facet i k, ← point_mem_facet j k, h]

def incident (j : Fin 5) : Set (Set Space) :=
  {F | IsFace body F ∧ dim F = 2 ∧ point j ∈ F}

private theorem incident_count (j : Fin 5) :
    (incident j).ncard = if j.val < 3 then 4 else 3 := by
  have heq : incident j = facet '' {i : Fin 6 | j ∈ indices i} := by
    ext F
    constructor
    · rintro ⟨hf, hd, hj⟩
      obtain ⟨i, rfl⟩ := (all_facets F).1 ⟨hf, hd⟩
      exact ⟨i, (point_mem_facet i j).1 hj, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨facet_face i, facet_dim i, (point_mem_facet i j).2 hi⟩
  have filter_eq : {i : Fin 6 | j ∈ indices i} =
      ↑(Finset.univ.filter fun i : Fin 6 => j ∈ indices i) := by ext i; simp
  rw [heq, facet_injective.injOn.ncard_image, filter_eq, Set.ncard_coe_finset]
  fin_cases j <;> decide

theorem witness :
    IsPolytope body ∧ dim body = 3 ∧ body.extremePoints ℝ = range point ∧
    (∀ F : Set Space, (IsFace body F ∧ dim F = 2) ↔ ∃ i : Fin 6, F = facet i) ∧
    (∀ i : Fin 6, (facet i).extremePoints ℝ = point '' (indices i : Set (Fin 5)) ∧
      ∀ u v : Fin 3, u ≠ v → dist (point (corner i u)) (point (corner i v)) = Real.sqrt 2) ∧
    ∀ j : Fin 5, (incident j).ncard = if j.val < 3 then 4 else 3 :=
  ⟨polytope_range point, body_dim, vertices, all_facets,
    fun i => ⟨facet_vertices i, facet_side i⟩, incident_count⟩

end
end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis2.Bipyramid

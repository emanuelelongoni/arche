import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Matching

/-! Geometry of the supporting-plane test for Steps 3–6. On a facet two common vertices with a second facet determine an edge. At a corner two such edges exhaust the possibilities. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Panels

open Set Function Module
open scoped Real RealInnerProductSpace EuclideanGeometry
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry FacetList Regular


theorem strict_dim {P F : Set Space} (h : IsPolytope P) (a : IsFace P F) (e : F ≠ P) :
    dim F < dim P := by
  refine lt_of_le_of_ne (dim_mono a.subset) (fun d => e ?_)
  obtain ⟨v,hv⟩ := a.1
  refine Subset.antisymm a.subset fun x hx => mem_of_span h a hv hx ?_
  rw [Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ a.subset) d]
  exact vsub_mem_vectorSpan ℝ hx (a.subset hv)

theorem large_face {P F : Set Space} (h : IsPolytope P) (a : IsFace P F) (e : F ≠ P)
    (many : 3 ≤ (F.extremePoints ℝ).ncard) : dim F = 2 ∧ dim P = 3 := by
  have b := strict_dim h a e
  have c : dim P ≤ 3 := by
    simpa [dim, Space] using (vectorSpan ℝ P).finrank_le
  have v := face_polytope h a
  obtain ⟨s,t,_⟩ := EulerSweep.euler v a.1
  rw [← vertex_number v] at many
  by_cases z : dim F = 0
  · rw [z] at t; omega
  by_cases u : dim F = 1
  · rw [u] at t s
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, t] at s
    norm_num at s
    omega
  omega

theorem crossing {P : Solid Space} {F G : Facet P} (d : F ≠ G)
    {x y : Vertex P} (ne : x ≠ y) (a : x ∈ verts F) (b : y ∈ verts F)
    (c : x ∈ verts G) (e : y ∈ verts G) : (edgeGraph P.body).Adj x y := by
  let K := F.val ∩ G.val
  obtain ⟨_,u,v,r⟩ := walls P.poly
  have hK : IsFace P.body K :=
    (faces P.poly u v r).1.2.2.1 _ _ F.property.1 G.property.1 ⟨x.val,a,c⟩
  have hF := face_polytope P.poly F.property.1
  have hG := face_polytope P.poly G.property.1
  have diff : K ≠ F.val := by
    intro eq
    have le : F.val ⊆ G.val := eq ▸ (inter_subset_right (s := F.val) (t := G.val))
    have less := strict_dim hG ((face_iff P.poly G.property.1 F.val).mpr
      ⟨F.property.1,le⟩) (fun eq' => d (Subtype.ext eq'))
    rw [F.property.2,G.property.2] at less
    exact lt_irrefl _ less
  have low := strict_dim hF ((face_iff P.poly F.property.1 K).mpr ⟨hK,inter_subset_left⟩) diff
  rw [F.property.2] at low
  have xK : x.val ∈ K.extremePoints ℝ := by rw [face_vertices hK]; exact ⟨x.property,a,c⟩
  have yK : y.val ∈ K.extremePoints ℝ := by rw [face_vertices hK]; exact ⟨y.property,b,e⟩
  have ne' := Subtype.val_injective.ne ne
  have k := eq_segment (face_polytope P.poly hK) (by omega) xK yK ne'
  exact ⟨ne', k ▸ hK⟩

variable {n m p q : ℕ} {s : ℝ}

/-- The rows list exactly the points attaining each supporting value 1. -/
structure Layout (n m p : ℕ) where
  x : Fin n → Space
  c : Fin m → Space
  row : Fin m → Set (Fin n)
  several : 0 < m
  polygon : 3 ≤ p
  proper : p < n
  peak : ∀ i j, i ≠ j → ⟪x i, x j⟫ < ⟪x i, x i⟫
  bound : ∀ f i, ⟪c f, x i⟫ ≤ 1
  hit : ∀ f i, ⟪c f, x i⟫ = 1 ↔ i ∈ row f
  size : ∀ f, (row f).ncard = p
  distinct : Injective row

namespace Layout
variable (L : Layout n m p)

abbrev body := convexHull ℝ (range L.x)
abbrev patch (f : Fin m) := panel (range L.x) (L.c f)

theorem poly : IsPolytope L.body := polytope_range L.x

theorem inject : Injective L.x := by
  intro i j h
  by_contra ne
  have a := L.peak i j ne
  rw [h] at a
  exact lt_irrefl _ a

theorem all_vertices : L.body.extremePoints ℝ = range L.x := by
  apply extreme_range
  intro i
  have a := face_hull L.x (singleton_nonempty i) (innerSL ℝ (L.x i)).toLinearMap
    ⟪L.x i,L.x i⟫ (by rintro j (rfl : j = i); rfl)
    (fun j hj => L.peak i j (Ne.symm (show j ≠ i from hj)))
  simpa only [image_singleton, convexHull_singleton] using a

theorem top (f) : topSet (range L.x) (L.c f) = L.x '' L.row f := by
  ext v
  constructor
  · rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨i,(L.hit f i).mp h,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨mem_range_self i,(L.hit f i).mpr hi⟩

theorem exposed_patch (f) : IsFace L.body (L.patch f) := by
  have ne : (L.row f).Nonempty :=
    (Set.ncard_pos (toFinite _)).mp (by rw [L.size]; exact lt_of_lt_of_le (by decide) L.polygon)
  unfold patch panel
  rw [L.top f]
  exact face_hull L.x ne (innerSL ℝ (L.c f)).toLinearMap 1 (fun i hi => (L.hit f i).mpr hi)
    (fun i hi => lt_of_le_of_ne (L.bound f i) (mt (L.hit f i).mp hi))

theorem corners (f) : (L.patch f).extremePoints ℝ = L.x '' L.row f := by
  have a := L.exposed_patch f
  unfold patch panel at a ⊢
  rw [L.top] at a ⊢
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rw [face_vertices a, L.all_vertices]
  exact fun _ h => ⟨image_subset_range _ _ h,subset_convexHull ℝ _ h⟩

theorem patch_dim (f) : dim (L.patch f) = 2 ∧ dim L.body = 3 := by
  apply large_face L.poly (L.exposed_patch f)
  · intro eq
    have t := L.corners f
    rw [eq,L.all_vertices] at t
    have same := congrArg Set.ncard t
    rw [ncard_range_of_injective L.inject, Nat.card_fin,ncard_image_of_injective _ L.inject,
       L.size] at same
    exact L.proper.ne same.symm
  · rw [L.corners,ncard_image_of_injective _ L.inject,L.size]
    exact L.polygon

def solid : Solid Space := ⟨L.body,L.poly,(L.patch_dim ⟨0,L.several⟩).2⟩
def point (i : Fin n) : Vertex L.solid :=
  ⟨L.x i,show L.x i ∈ L.body.extremePoints ℝ from L.all_vertices.symm ▸ mem_range_self i⟩
def facet (f : Fin m) : Facet L.solid := ⟨_,L.exposed_patch f,(L.patch_dim f).1⟩

theorem onto : Surjective L.point := by
  rintro ⟨v,h⟩
  change v ∈ L.body.extremePoints ℝ at h
  rw [L.all_vertices] at h
  obtain ⟨i,rfl⟩ := h
  exact ⟨i,rfl⟩

theorem points : Injective L.point := fun _ _ e => L.inject (congrArg Subtype.val e)
theorem facets : Injective L.facet := by
  intro f g h
  have e : L.patch f = L.patch g := congrArg Subtype.val h
  have s := L.corners f
  rw [e,L.corners] at s
  exact L.distinct ((image_eq_image L.inject).mp s.symm)

theorem member (f i) : L.point i ∈ verts (L.facet f) ↔ i ∈ L.row f := by
  have a := L.corners f
  rw [face_vertices (L.exposed_patch f)] at a
  change L.x i ∈ L.patch f ↔ _
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := a.subset ⟨(L.point i).property,h⟩
    exact L.inject e ▸ hj
  · exact fun h => (a.symm.subset (mem_image_of_mem L.x h)).2

end Layout

end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Panels

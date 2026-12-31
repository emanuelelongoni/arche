import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Shared
import Arche.Lessons.Polytopes.Football
import Arche.Lessons.Polytopes.Balinski

namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Shared
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions


structure Solid (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  body : Set W
  poly : IsPolytope body
  three : dim body = 3

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {P : Solid W}

abbrev Vertex (P : Solid W) := ↥(P.body.extremePoints ℝ)
abbrev Face (P : Solid W) (k : ℕ) := {F : Set W // IsFace P.body F ∧ dim F = k}
abbrev Edge (P : Solid W) := Face P 1
abbrev Facet (P : Solid W) := Face P 2
variable {k : ℕ}

def verts (K : Face P k) : Set (Vertex P) := {u | u.val ∈ K.val}
def through (v : Vertex P) : Set (Facet P) := {F | v.val ∈ F.val}
def aboveEdge (e : Edge P) : Set (Facet P) := {F | e.val ⊆ F.val}
def between (v : Vertex P) (F : Facet P) : Set (Edge P) :=
  {e | v.val ∈ e.val ∧ e.val ⊆ F.val}

def Kind (P : Solid W) (p q : ℕ) : Prop :=
  (∀ F : Facet P, (verts F).ncard = p) ∧ (∀ v : Vertex P, (through v).ncard = q)

@[ext] structure Flag (P : Solid W) where
  v : Vertex P
  e : Edge P
  f : Facet P
  ve : v.val ∈ e.val
  ef : e.val ⊆ f.val

omit [FiniteDimensional ℝ W] in
theorem Flag.vf (x : Flag P) : x.v.val ∈ x.f.val := x.ef x.ve

instance (P : Solid W) : Finite (Vertex P) := ((twoDescriptions _).2 P.poly).1.to_subtype

instance (P : Solid W) (k : ℕ) : Finite (Face P k) :=
  (Set.Finite.subset (finite_faces P.poly)
    (show {F | IsFace P.body F ∧ dim F = k} ⊆ _ from fun _ h => h.1)).to_subtype

instance (P : Solid W) : Finite (Flag P) :=
  Finite.of_injective (fun x : Flag P => (x.v, x.e, x.f)) fun _ _ h => by
    simp only [Prod.mk.injEq] at h
    exact Flag.ext h.1 h.2.1 h.2.2

omit [FiniteDimensional ℝ W] in
theorem img (F : Face P k) :
    Subtype.val '' verts F = F.val.extremePoints ℝ := by
  rw [face_vertices F.property.1]
  ext u
  exact ⟨by rintro ⟨v,h,rfl⟩; exact ⟨v.property,h⟩, fun h => ⟨⟨u,h.1⟩,h.2,rfl⟩⟩

theorem hull (F : Face P k) : convexHull ℝ (Subtype.val '' verts F) = F.val := by
  rw [img, ← ((twoDescriptions _).2 (face_polytope P.poly F.property.1)).2]

theorem reflects {i j : ℕ} (e : Face P i) (f : Face P j) :
    verts e ⊆ verts f ↔ e.val ⊆ f.val := by
  refine ⟨fun h => ?_, fun h _ hu => h hu⟩
  have le := convexHull_mono (𝕜 := ℝ) (image_mono (f := Subtype.val) h)
  rwa [hull, hull] at le

theorem det : Injective (verts (P := P) (k := k)) :=
  fun x y h => Subtype.ext (Subset.antisymm ((reflects x y).mp h.subset)
    ((reflects y x).mp h.symm.subset))

theorem ends (e : Edge P) : (verts e).ncard = 2 := by
  rw [← ncard_image_of_injective _ Subtype.val_injective, img, ← vertex_number
    (face_polytope P.poly e.property.1)]
  obtain ⟨s, top, -⟩ := EulerSweep.euler (face_polytope P.poly e.property.1) e.property.1.1
  rw [e.property.2] at s top
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, top] at s
  norm_num at s
  omega

theorem covers (e : Edge P) : (aboveEdge e).ncard = 2 := by
  have eq : Subtype.val '' aboveEdge e = {F | IsFace P.body F ∧ dim F = 2 ∧ e.val ⊆ F} := by
    ext F
    exact ⟨by rintro ⟨u,h,rfl⟩; exact ⟨u.property.1,u.property.2,h⟩,
      fun h => ⟨⟨F,h.1,h.2.1⟩,h.2.2,rfl⟩⟩
  rw [← ncard_image_of_injective _ Subtype.val_injective, eq]
  exact two_faces P.poly P.three e.property.1 e.property.2

theorem in_corner (v : Vertex P) (F : Facet P) (m : v.val ∈ F.val) :
    (between v F).ncard = 2 := by
  have eq : Subtype.val '' between v F = {K | IsFace F.val K ∧ dim K = 1 ∧ v.val ∈ K} := by
    ext K
    change _ ↔ IsFace F.val K ∧ dim K = 1 ∧ v.val ∈ K
    rw [face_iff P.poly F.property.1]
    exact ⟨by rintro ⟨e,h,rfl⟩; exact ⟨⟨e.property.1,h.2⟩,e.property.2,h.1⟩,
      fun h => ⟨⟨K,h.1.1,h.2.1⟩,⟨h.2.2,h.1.2⟩,rfl⟩⟩
  rw [← ncard_image_of_injective _ Subtype.val_injective, eq]
  exact polygon_vertex (face_polytope P.poly F.property.1) F.property.2
    (by rw [face_vertices F.property.1]; exact ⟨v.property, m⟩)
end
end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry


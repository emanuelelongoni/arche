import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Panels

/-! To check the list it suffices to give, at each corner of each panel, two neighbours and one more supporting polygon across each of the two proposed sides. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Rims

open Set Function Module
open scoped Real RealInnerProductSpace EuclideanGeometry
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry FacetList Regular Panels


variable {n m p q : ℕ} {s : ℝ} (L : Layout n m p)

def Step (s : ℝ) (f : Fin m) (i j : Fin n) : Prop :=
  i ≠ j ∧ j ∈ L.row f ∧ dist (L.x i) (L.x j) ^ 2 = s ^ 2 ∧
  ∃ g, g ≠ f ∧ i ∈ L.row g ∧ j ∈ L.row g

def Links (s : ℝ) : Prop :=
  ∀ f, ∀ i ∈ L.row f, ∃ j k, j ≠ k ∧ Step L s f i j ∧ Step L s f i k ∧
    dist (L.x j) (L.x k) ^ 2 = chord p s

theorem near {f i j} (hi : i ∈ L.row f) (h : Step L s f i j) :
    L.point j ∈ around (L.facet f) (L.point i) := by
  obtain ⟨ne,hj,_,g,d,a,b⟩ := h
  have v := (L.member f j).mpr hj
  exact ⟨v,crossing (L.facets.ne d.symm) (L.points.ne ne)
    ((L.member f i).mpr hi) v ((L.member g i).mpr a) ((L.member g j).mpr b)⟩

theorem local_test (h : Links L s) {f i} (hi : i ∈ L.row f) :
    (∀ y ∈ around (L.facet f) (L.point i), ∃ j, y = L.point j ∧ Step L s f i j) ∧
    (∀ y ∈ around (L.facet f) (L.point i), ∀ z ∈ around (L.facet f) (L.point i),
      y ≠ z → dist y.val z.val ^ 2 = chord p s) := by
  obtain ⟨j,k,ne,a,b,c⟩ := h f i hi
  have eq : around (L.facet f) (L.point i) = {L.point j,L.point k} :=
    (eq_of_subset_of_ncard_le (insert_subset (near L hi a)
      (singleton_subset_iff.mpr (near L hi b))) (by
        rw [around_card ((L.member f i).mpr hi),ncard_pair (L.points.ne ne)])).symm
  rw [eq]
  simp only [mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro y (rfl|rfl)
    · exact ⟨j,rfl,a⟩
    · exact ⟨k,rfl,b⟩
  · rintro y (rfl|rfl) z (rfl|rfl) d
    · exact (d rfl).elim
    · exact c
    · rw [dist_comm]; exact c
    · exact (d rfl).elim

/-- Step 2. Every actual side has the required different polygon. -/
theorem test (h : Links L s) : Test (range L.x) L.c := by
  refine ⟨?_,fun f => ⟨(L.patch_dim f).1,(L.top f).trans (L.corners f).symm⟩,?_⟩
  · rintro f _ ⟨i,rfl⟩
    exact L.bound f i
  intro f K hK dK
  obtain ⟨a,b⟩ := (face_iff L.poly (L.exposed_patch f) K).mp hK
  let e : Edge L.solid := ⟨K,a,dK⟩
  obtain ⟨x,y,d,eq⟩ := Set.ncard_eq_two.mp (ends e)
  obtain ⟨i,rfl⟩ := L.onto x
  have adj := (Matching.edge d).mpr ⟨e,eq⟩
  have sub : verts e ⊆ verts (L.facet f) := (reflects _ _).mpr b
  rw [eq,insert_subset_iff,singleton_subset_iff] at sub
  have hi := (L.member f i).mp sub.1
  obtain ⟨j,rfl,_,_,_,g,ne,c,v⟩ := (local_test L h hi).1 y ⟨sub.2,adj⟩
  refine ⟨g,fun he => L.facets.ne ne (Subtype.ext he),?_⟩
  apply (face_iff L.poly (L.exposed_patch g) K).mpr
  refine ⟨a,(reflects e (L.facet g)).mp ?_⟩
  rw [eq]
  exact insert_subset ((L.member g i).mpr c) (singleton_subset_iff.mpr ((L.member g j).mpr v))

theorem all_facets (h : Links L s) : Surjective L.facet := by
  have c := (criterion (finite_range L.x) L.solid.three (test L h)).mpr L.several
  intro F
  obtain ⟨f,e⟩ := (c F.val).mp F.property
  exact ⟨f,Subtype.ext e.symm⟩

theorem shape (h : Links L s) (col : ∀ i, {f | i ∈ L.row f}.ncard = q) :
    Kind L.solid p q := by
  constructor
  · intro F
    obtain ⟨f,rfl⟩ := all_facets L h F
    rw [← ncard_image_of_injective _ Subtype.val_injective, img]
    change ((L.patch f).extremePoints ℝ).ncard = p
    rw [L.corners, ncard_image_of_injective _ L.inject,L.size]
  · intro v
    obtain ⟨i,rfl⟩ := L.onto v
    have e : through (L.point i) = L.facet '' {f | i ∈ L.row f} := by
      ext F
      obtain ⟨f,rfl⟩ := all_facets L h F
      change L.point i ∈ verts (L.facet f) ↔ _
      rw [L.member]
      exact ⟨fun a => ⟨f,a,rfl⟩, by
        rintro ⟨g,hg,eq⟩
        exact L.facets eq ▸ (show i ∈ L.row g from hg)⟩
    rw [e,ncard_image_of_injective _ L.facets,col]

theorem solid_regular (pos : 0 < s) (h : Links L s)
    (col : ∀ i, {f | i ∈ L.row f}.ncard = q) : IsRegular L.solid p q s := by
  have side (F : Facet L.solid) (y) (hy : y ∈ verts F) (x) (hx : x ∈ around F y) :
      dist x.val y.val = s := by
    obtain ⟨f,rfl⟩ := all_facets L h F
    obtain ⟨i,rfl⟩ := L.onto y
    obtain ⟨j,rfl,_,_,a,_⟩ := (local_test L h ((L.member f i).mp hy)).1 x hx
    rw [dist_comm]
    exact (sq_eq_sq₀ dist_nonneg pos.le).mp a
  refine ⟨shape L h col,pos,side,?_⟩
  intro F y hy x hx z hz ne
  apply (cosine L.polygon pos (side F y hy x hx) (side F y hy z hz)).mpr
  obtain ⟨f,rfl⟩ := all_facets L h F
  obtain ⟨i,rfl⟩ := L.onto y
  exact (local_test L h ((L.member f i).mp hy)).2 x hx z hz ne

/-- Formulation directly on a set of points, with the dimension and the
vertex set asserted as conclusions. -/
def Realizes (X : Set Space) (p q : ℕ) (s : ℝ) : Prop :=
  ∃ P : Solid Space, P.body = convexHull ℝ X ∧ P.body.extremePoints ℝ = X ∧
    IsRegular P p q s

theorem realizes (pos : 0 < s) (h : Links L s) (col : ∀ i, {f | i ∈ L.row f}.ncard = q) :
    Realizes (range L.x) p q s :=
  ⟨L.solid,rfl,L.all_vertices,solid_regular L pos h col⟩

end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Rims

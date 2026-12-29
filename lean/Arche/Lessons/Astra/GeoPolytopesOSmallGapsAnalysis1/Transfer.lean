import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Matching

/-! Affine coordinate changes on the span of a solid. Invertibility is required only on the polytope, so the surrounding Euclidean space may have any finite dimension. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Transfer

open Set Function Module
open scoped Real RealInnerProductSpace EuclideanGeometry
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry FacetList Pattern


variable {W U : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {P : Solid W} {Q : Solid U} {A K : Set W} {f : W →ᵃ[ℝ] U} {g : U →ᵃ[ℝ] W}

omit [FiniteDimensional ℝ U] in
theorem dim_image_le (e : W →ᵃ[ℝ] U) (S : Set W) : dim (e '' S) ≤ dim S := by
  rw [dim, ← e.map_vectorSpan]
  exact Submodule.finrank_map_le _ _

theorem dim_image (h : LeftInvOn g f A) : dim (f '' A) = dim A :=
  le_antisymm (dim_image_le _ _) (by
    have d := dim_image_le g (f '' A)
    rwa [h.image_image] at d)

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ U] in
theorem poly_image (e : W →ᵃ[ℝ] U) (a : IsPolytope A) : IsPolytope (e '' A) := by
  obtain ⟨S,fin,rfl⟩ := a
  exact ⟨_,fin.image e,e.image_convexHull _⟩

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ U] in
theorem face_image (h : LeftInvOn g f A) (a : IsFace A K) : IsFace (f '' A) (f '' K) := by
  obtain ⟨ne,c,rfl⟩ := a
  have cmp (x) (hx : x ∈ A) (y) (hy : y ∈ A) :
      c (g.linear (f y)) ≤ c (g.linear (f x)) ↔ c y ≤ c x := by
    rw [← sub_nonpos, ← map_sub, ← map_sub, ← sub_nonpos (a := c y), ← map_sub c y x]
    have eq : g.linear (f y - f x) = y - x := by
      change g.linear (f y -ᵥ f x) = _
      rw [g.linear_apply_vsub, h hy, h hx]
      rfl
    rw [eq]
  refine ⟨ne.image f, c.comp g.linear, ?_⟩
  ext u
  constructor
  · rintro ⟨x,⟨hx,m⟩,rfl⟩
    refine ⟨mem_image_of_mem _ hx,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (cmp x hx y hy).mpr (m y hy)
  · rintro ⟨⟨x,hx,rfl⟩,m⟩
    exact ⟨x,⟨hx,fun y hy => (cmp x hx y hy).mp (m _ (mem_image_of_mem _ hy))⟩,rfl⟩

theorem vertex_image (a : IsPolytope A) (h : LeftInvOn g f A)
    {x : W} (hx : x ∈ A.extremePoints ℝ) : f x ∈ (f '' A).extremePoints ℝ := by
  have face := face_image h (singleton_face a hx)
  rw [image_singleton] at face
  obtain ⟨y,hy,e⟩ := (face_dim_zero (poly_image f a) _).mp ⟨face,dim_singleton _⟩
  rwa [singleton_injective e]

theorem change (h : LeftInvOn g f P.body) (u : f '' P.body = Q.body) :
    ∃ φ : Vertex P ≃ Vertex Q, Preserves φ ∧ ∀ x, (φ x).val = f x.val := by
  have inv : LeftInvOn f g Q.body := by
    rw [← u]
    rintro _ ⟨x,hx,rfl⟩
    rw [h hx]
  have v : g '' Q.body = P.body := by rw [← u,h.image_image]
  let φ : Vertex P ≃ Vertex Q :=
    { toFun := fun x => ⟨f x.val,by rw [← u]; exact vertex_image P.poly h x.property⟩
      invFun := fun y => ⟨g y.val,by rw [← v]; exact vertex_image Q.poly inv y.property⟩
      left_inv := fun x => Subtype.ext (h x.property.1)
      right_inv := fun y => Subtype.ext (inv y.property.1) }
  have pre (x : Vertex P) (S : Set (Vertex P)) : φ x ∈ φ '' S ↔ x ∈ S := by simp
  have carries (k : ℕ) : Carries φ k := by
    intro S
    constructor
    · rintro ⟨e,rfl⟩
      let F : Face Q k := ⟨f '' e.val, by rw [← u]; exact face_image h e.property.1,
        (dim_image (h.mono e.property.1.subset)).trans e.property.2⟩
      refine ⟨F,?_⟩
      ext y
      obtain ⟨x,rfl⟩ := φ.surjective y
      rw [pre]
      change f x.val ∈ f '' e.val ↔ x.val ∈ e.val
      exact ⟨by
          rintro ⟨w,hw,eq⟩
          rwa [← h.injOn (e.property.1.subset hw) x.property.1 eq],
        fun hx => mem_image_of_mem _ hx⟩
    · rintro ⟨F,hF⟩
      let e : Face P k := ⟨g '' F.val, by rw [← v]; exact face_image inv F.property.1,
        (dim_image (inv.mono F.property.1.subset)).trans F.property.2⟩
      refine ⟨e,?_⟩
      ext x
      rw [← pre x S, ← hF]
      change x.val ∈ g '' F.val ↔ f x.val ∈ F.val
      constructor
      · rintro ⟨w,hw,eq⟩
        rwa [← eq, inv (F.property.1.subset hw)]
      · exact fun m => ⟨_,m,h x.property.1⟩
  exact ⟨φ,⟨carries 1,carries 2⟩,fun _ => rfl⟩

end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Transfer

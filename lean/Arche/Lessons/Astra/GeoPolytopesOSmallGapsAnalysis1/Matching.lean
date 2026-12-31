import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Regular

/-! Step 7. A pattern bijection carries neighbours to neighbours and scales all the distances within a facet by the ratio of the sides. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Matching

open Set Function Module
open scoped Real RealInnerProductSpace EuclideanGeometry
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry FacetList Regular Pattern


variable {W U V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Solid W} {Q : Solid U} {R : Solid V} {p q k : ℕ} {s t : ℝ}

theorem edge {x y : Vertex P} (ne : x ≠ y) :
    (edgeGraph P.body).Adj x y ↔ ∃ e : Edge P, verts e = {x,y} := by
  constructor
  · intro a
    let e : Edge P := ⟨_,a.2,dim_segment a.1⟩
    have sub : ({x,y} : Set _) ⊆ verts e := by
      exact insert_subset (show x.val ∈ segment ℝ x.val y.val from left_mem_segment ℝ _ _)
        (singleton_subset_iff.mpr (right_mem_segment ℝ _ _))
    exact ⟨e,(eq_of_subset_of_ncard_le sub (by rw [ends, ncard_pair ne])).symm⟩
  · rintro ⟨e,h⟩
    have eq := hull e
    rw [h, image_pair, convexHull_pair] at eq
    exact ⟨Subtype.val_injective.ne ne, eq.symm ▸ e.property.1⟩

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ U] [FiniteDimensional ℝ V] in
theorem compose {φ : Vertex P ≃ Vertex Q} {ψ : Vertex Q ≃ Vertex R}
    (h : Carries φ k) (g : Carries ψ k) : Carries (φ.trans ψ) k := by
  intro S
  rw [h S, g (φ '' S), image_image]
  rfl

omit [FiniteDimensional ℝ W] [FiniteDimensional ℝ U] in
theorem reverse {φ : Vertex P ≃ Vertex Q} (h : Carries φ k) : Carries φ.symm k := by
  intro S
  rw [h (φ.symm '' S), φ.image_symm_image]

theorem preserves_edge {φ : Vertex P ≃ Vertex Q} (h : Carries φ 1)
    {x y : Vertex P} (a : (edgeGraph P.body).Adj x y) :
    (edgeGraph Q.body).Adj (φ x) (φ y) := by
  rw [edge (φ.injective.ne a.ne),← image_pair,← h]
  exact (edge a.ne).mp a

theorem lengths (a : IsRegular P p q s) (b : IsRegular Q p q t)
    {φ : Vertex P ≃ Vertex Q} (h : Preserves φ)
    (F : Facet P) {x z} (hx : x ∈ verts F) (hz : z ∈ verts F) :
    dist x.val z.val = s / t * dist (φ x).val (φ z).val := by
  obtain ⟨G,hG⟩ := (h.2 (verts F)).mp ⟨F,rfl⟩
  have mem {y} (m : y ∈ verts F) : φ y ∈ verts G := by
    rw [hG]; exact mem_image_of_mem _ m
  have near {y u} (m : u ∈ around F y) : φ u ∈ around G (φ y) :=
    ⟨mem m.1,preserves_edge h.1 m.2⟩
  by_cases ne : x = z
  · subst z; simp
  by_cases adj : (edgeGraph P.body).Adj x z
  · rw [a.side F z hz x ⟨hx,adj.symm⟩,
      b.side G _ (mem hz) _ (near (y := z) ⟨hx,adj.symm⟩),div_mul_cancel₀ _ b.pos.ne']
  have hp := (kind_bounds a.kind).1
  have small : (verts F).ncard ≤ 5 := by
    rw [a.kind.1]
    have := classification a
    unfold Arche.Lessons.Reflections.Platonic.pairs at this
    omega
  obtain ⟨y,hy,l,r⟩ := middle small hx hz ne adj
  have d := (cosine hp a.pos (a.side _ _ hy _ l) (a.side _ _ hy _ r)).mp
    (a.angles _ _ hy _ l _ r ne)
  have e := (cosine hp b.pos (b.side _ _ (mem hy) _ (near l))
    (b.side _ _ (mem hy) _ (near r))).mp (b.angles _ _ (mem hy) _ (near l) _ (near r)
      (φ.injective.ne ne))
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (div_nonneg a.pos.le b.pos.le) dist_nonneg)).mp
  rw [d,mul_pow,e]
  unfold chord
  have tp := b.pos
  field_simp

end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Matching

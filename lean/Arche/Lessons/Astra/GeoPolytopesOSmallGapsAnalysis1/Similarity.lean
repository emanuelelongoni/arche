import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Frame
import Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Rigidity

/-! Step 7 of the classification. Scale, match the flags, compare within each polygon, and apply Cauchy's theorem. -/

noncomputable section
namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Similarity

open Set Function Module
open scoped Real RealInnerProductSpace EuclideanGeometry
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry FacetList Regular Pattern Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Frame Matching


open Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Rigidity

theorem cell {P : Solid Space} (S : Set (Vertex P)) :
    Cell S ↔ (∃ e : Edge P, verts e = S) ∨ ∃ F : Facet P, verts F = S := by
  apply or_congr
  · constructor
    · rintro ⟨x,y,h,rfl⟩
      exact (edge h.ne).mp h
    · rintro ⟨e,rfl⟩
      obtain ⟨x,y,ne,eq⟩ := Set.ncard_eq_two.mp (ends e)
      exact ⟨x,y,(edge ne).mpr ⟨e,eq⟩,eq⟩
  · exact ⟨fun ⟨K,h,e⟩ => ⟨⟨K,h⟩,e.symm⟩,fun ⟨F,e⟩ => ⟨F.val,F.property,e.symm⟩⟩

theorem unique_form {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {P Q : Solid W} {p q : ℕ} {s t : ℝ}
    (a : IsRegular P p q s) (b : IsRegular Q p q t) : Similar P Q := by
  have hr := div_pos a.pos b.pos
  let A := model P one_pos
  let B := model Q hr
  obtain ⟨i,hi,di⟩ := transport P one_pos
  obtain ⟨j,hj,dj⟩ := transport Q hr
  obtain ⟨φ,⟨hφ,_⟩,_⟩ := Pattern.one a.kind b.kind (Classical.arbitrary _) (Classical.arbitrary _)
  let ψ : Vertex A ≃ Vertex B := i.symm.trans (φ.trans j)
  have pres : Preserves ψ :=
    ⟨compose (Matching.reverse hi.1) (compose hφ.1 hj.1),
      compose (Matching.reverse hi.2) (compose hφ.2 hj.2)⟩
  have inc (S : Set (Vertex A)) : Cell S ↔ Cell (ψ '' S) := by
    rw [cell (P := A), cell (P := B),pres.1 S,pres.2 S]
  have metric : Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Opening.Preserves
      (fun x => (ψ x).val) := by
    rintro u v ⟨K,hK,hu,hv⟩
    obtain ⟨x,rfl⟩ := i.surjective u
    obtain ⟨z,rfl⟩ := i.surjective v
    have e (x) : ψ (i x) = j (φ x) := by simp [ψ]
    let G : Facet A := ⟨K,hK⟩
    obtain ⟨F,m⟩ := (Matching.reverse hi.2 (verts G)).mp ⟨G,rfl⟩
    have mem {y} (h : (i y).val ∈ K) : y ∈ verts F := by
      rw [m]; exact ⟨i y,h,i.symm_apply_apply _⟩
    dsimp only
    rw [e,e,dj,di,one_mul]
    exact (lengths a b hφ F (mem hu) (mem hv)).symm
  obtain ⟨g,hg,_,im⟩ := Arche.Lessons.Astra.GeoCauchyNMissingGeometry1.Rigidity.certificate
    A.poly A.three B.poly B.three ψ inc metric
  exact lift_similarity P Q hr g hg im

end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Similarity

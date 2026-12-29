import Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Paths

namespace Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.FacetList
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open scoped Real ENNReal
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Shared
open Arche.Lessons.Polytopes
open Arche.Lessons.Polytopes.Shared Faces Football Sections Shared2 TwoDescriptions
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Geometry
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Exchanges
open Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1 Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.Paths Module


/-!
Step 2 of geo.polytopes.regular-solids.proof, tested separately.
The closure test forces the collection to be empty or complete.
-/
abbrev Space := EuclideanSpace ℝ (Fin 3)
open scoped RealInnerProductSpace

def topSet (X : Set Space) (c : Space) := {x | x ∈ X ∧ ⟪c,x⟫ = 1}
def panel (X : Set Space) (c : Space) := convexHull ℝ (topSet X c)

/-- A list as in the detailed version of Step 2. A second polygon
must be geometrically different, even if a normal occurs twice. -/
def Test {k : ℕ} (X : Set Space) (c : Fin k → Space) : Prop :=
  (∀ i, ∀ x ∈ X, ⟪c i,x⟫ ≤ 1) ∧
  (∀ i, dim (panel X (c i)) = 2 ∧
    topSet X (c i) = (panel X (c i)).extremePoints ℝ) ∧
  (∀ i K, IsFace (panel X (c i)) K → dim K = 1 →
    ∃ j, panel X (c j) ≠ panel X (c i) ∧ IsFace (panel X (c j)) K)

def Complete {k : ℕ} (X : Set Space) (c : Fin k → Space) : Prop :=
  ∀ F, (IsFace (convexHull ℝ X) F ∧ dim F = 2) ↔ ∃ i, F = panel X (c i)

theorem exposed {X : Set Space} (fin : X.Finite) {c : Space}
    (le : ∀ x ∈ X, ⟪c,x⟫ ≤ 1) (two : dim (panel X c) = 2) :
    IsFace (convexHull ℝ X) (panel X c) := by
  let : Finite X := fin.to_subtype
  let f : X → Space := Subtype.val
  let I := {i : X | ⟪c,f i⟫ = 1}
  have eq : f '' I = topSet X c := by
    ext x
    exact ⟨by rintro ⟨i,h,rfl⟩; exact ⟨i.property,h⟩, fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩⟩
  have ran : range f = X := by
    ext x
    exact ⟨by rintro ⟨i,rfl⟩; exact i.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩
  have ne : I.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.image_empty] at eq
    unfold panel at two
    rw [← eq, convexHull_empty, dim, vectorSpan_empty, finrank_bot] at two
    contradiction
  have h := face_hull f ne (innerSL ℝ c).toLinearMap 1 (fun _ m => m)
    (fun i m => lt_of_le_of_ne (le _ i.property) m)
  rwa [ran,eq] at h

theorem criterion {k : ℕ} {X : Set Space} (fin : X.Finite) (d : dim (convexHull ℝ X) = 3)
    {c : Fin k → Space} (test : Test X c) : Complete X c ↔ 0 < k := by
  let P : Solid Space := ⟨convexHull ℝ X,⟨X,fin,rfl⟩,d⟩
  have facet (i) : IsFace P.body (panel X (c i)) ∧ dim (panel X (c i)) = 2 :=
    ⟨exposed fin (test.1 i) (test.2.1 i).1, (test.2.1 i).1⟩
  constructor
  · intro h
    let x := Classical.arbitrary (Flag P)
    obtain ⟨i,-⟩ := (h x.f.val).mp x.f.property
    exact Nat.zero_lt_of_lt i.isLt
  intro hk
  let listed (x : Flag P) := ∃ i, x.f.val = panel X (c i)
  have hc : Holds (Exchanges.c P) listed := by
    apply holds
    rintro x ⟨i,hi⟩
    have side : IsFace x.f.val x.e.val :=
      (face_iff P.poly x.f.property.1 _).mpr ⟨x.e.property.1,x.ef⟩
    rw [hi] at side
    obtain ⟨j,diff,hj⟩ := test.2.2 i x.e.val side x.e.property.2
    let z : Flag P := ⟨x.v,x.e,⟨_,facet j⟩,x.ve,hj.subset⟩
    rcases by_c x z rfl rfl with he|he
    · exact (diff ((congrArg (fun u : Flag P => u.f.val) he).trans hi)).elim
    · exact ⟨j,congrArg (fun u : Flag P => u.f.val) he.symm⟩
  let i : Fin k := ⟨0,hk⟩
  obtain ⟨start,hs⟩ := onto_f (P := P) ⟨_,facet i⟩
  have initial : listed start := ⟨i,congrArg Subtype.val hs⟩
  intro F
  constructor
  · intro hF
    obtain ⟨y,hy⟩ := onto_f (P := P) ⟨F,hF⟩
    obtain ⟨j,hj⟩ := ((flags P).connected listed (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      hc start y).mp initial
    exact ⟨j,(congrArg Subtype.val hy.symm).trans hj⟩
  · rintro ⟨j,rfl⟩
    exact facet j

/-- Four affinely independent points in real three-space and the empty list. -/
theorem counterexample :
    ∃ (X : Set Space) (c : Fin 0 → Space), X.Finite ∧ dim (convexHull ℝ X) = 3 ∧
      Test X c ∧ ¬Complete X c := by
  obtain ⟨v⟩ : Nonempty (AffineBasis (Fin 4) ℝ Space) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by
      rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  let X := range v
  have fin : X.Finite := finite_range _
  have dimX : dim (convexHull ℝ X) = 3 := by
    rw [dim, vectorSpan_hull]
    exact v.ind.finrank_vectorSpan (by decide)
  have test : Test X (Fin.elim0 : Fin 0 → Space) :=
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  exact ⟨X,Fin.elim0,fin,dimX,test,fun h => (Nat.lt_irrefl 0) ((criterion fin dimX test).mp h)⟩
end
end Arche.Lessons.Astra.GeoPolytopesOSmallGapsAnalysis1.FacetList


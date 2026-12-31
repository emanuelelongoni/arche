import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripFields

/-! Pull back a strip decomposition by a diffeomorphism. Its chart strips and divisions are literally unchanged, and the same edge labels still occur. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.PullNet

open Set Metric Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Arche.Lessons.VectorFields.Rotation Arche.Lessons.VectorFields.RotationSum
open Shared ChartMetric MatchEdges StripFields
open scoped Manifold RealInnerProductSpace
open Arche.Lessons.Manifolds.ChartFields
open Function
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000


variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [IsManifold (𝓡 2) 1 S]

abbrev Push (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] :=
  Diffeomorph (𝓡 2) (𝓡 2) S S ∞

def pull (d : Push S) (T : Sheet S) : Sheet S where
  s := T.s
  c := d.toPartialDiffeomorph.trans T.c
  target := fun _ h => ⟨T.target h,mem_univ _⟩

lemma pull_membership (d : Push S) (T : Sheet S) (R : Set ℂ) (x : S) :
    x ∈ (pull d T).c.symm '' R ↔ d x ∈ T.c.symm '' R := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z,hz,(d.apply_symm_apply _).symm⟩
  · rintro ⟨z,hz,e⟩
    refine ⟨z,hz,?_⟩
    change d.symm (T.c.symm z) = x
    rw [e,d.symm_apply_apply]

lemma pull_edge (d : Push S) (T : Sheet S) (p : T.s.Segment) :
    (pull d T).edge p = d.symm '' T.edge p := by
  unfold Sheet.edge
  rw [image_image]
  rfl

variable {ι K : Type}
/-- A net of chart strips, in the form produced by Steps 4, 6, 7 and 8
of strips. Each side is split at the corners on it. The edge labels can
be any type, including the vertices of the order complex in part (b). -/
structure Net (S : Type) [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    (ι K : Type) (lines : Set S) where
  face : ι → Sheet S
  divide : ∀ i, (face i).s.Cuts
  label : ∀ i, (face i).s.Occ (divide i) → K
  once : ∀ i, Injective (label i)
  agree : ∀ i j x y, label i x = label j y →
    (face i).edge ((face i).s.part (divide i) x) =
    (face j).edge ((face j).s.part (divide j) y)
  dis : ∀ i j, i ≠ j → Disjoint (face i).interior (face j).interior
  off : ∀ x ∉ lines, ∃ i, x ∈ (face i).interior
  on_lines : ∀ i, (face i).c.symm '' (face i).s.rim ⊆ lines

variable {lines : Set S} (A : Net S ι K lines)

lemma unique {x : S} (avoid : x ∉ lines) : ∃! i, x ∈ (A.face i).closed := by
  obtain ⟨i,hi⟩ := A.off x avoid
  refine ⟨i,?_,?_⟩
  · obtain ⟨z,hz,rfl⟩ := hi
    exact ⟨z,⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩,rfl⟩
  · rintro j ⟨z,hz,e⟩
    by_contra ne
    have inface : z ∈ (A.face j).s.inside :=
      by_contra fun h => avoid (A.on_lines j ⟨z,⟨hz,h⟩,e⟩)
    exact Set.disjoint_left.mp (A.dis j i ne) ⟨z,inface,e⟩ hi

lemma clear (d : Push S) (V : Indexed S) (avoid : ∀ x ∈ V.Z, d x ∉ lines)
    (i : ι) : V.clear (pull d (A.face i)) := by
  intro z hz h
  apply avoid _ h
  apply A.on_lines i
  exact ⟨z,hz,(d.apply_symm_apply _).symm⟩

/-- Step 1 and the final assembly. Only the Whitney embedding and the
two-face count are needed after choosing a push avoiding the lines. -/
theorem sum [Fintype ι] [T2Space S] [CompactSpace S]
    (V W : Indexed S) (d : Push S)
    (avoid : ∀ x ∈ V.Z ∪ W.Z, d x ∉ lines)
    (two : ∀ i x, {j | A.label i x ∈ range (A.label j)}.ncard = 2) :
    ∑ x ∈ V.Z, V.N x = ∑ x ∈ W.Z, W.N x := by
  obtain ⟨n,F,hF,_,hi⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := S)
  let H : Immersion S (EuclideanSpace ℝ (Fin n)) := ⟨F,hF,hi⟩
  refine StripFields.compare H V W (fun i => pull d (A.face i)) A.divide
    (clear A d V fun x hx => avoid x (Finset.mem_union.mpr (.inl hx)))
    (clear A d W fun x hx => avoid x (Finset.mem_union.mpr (.inr hx)))
    ?_ ?_ A.label A.once two ?_
  · intro x hx
    obtain ⟨i,h,un⟩ := unique A (avoid x hx)
    exact ⟨i,(pull_membership _ _ _ _).mpr h,fun j hj => un j ((pull_membership _ _ _ _).mp hj)⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (A.dis i j ne) ((pull_membership d (A.face i) _ x).mp hx)
        ((pull_membership d (A.face j) _ x).mp hy)
  · intro i j x y eq
    exact (pull_edge d (A.face i) _).trans ((congrArg (image d.symm) (A.agree i j x y eq)).trans
      (pull_edge d (A.face j) _).symm)

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.PullNet

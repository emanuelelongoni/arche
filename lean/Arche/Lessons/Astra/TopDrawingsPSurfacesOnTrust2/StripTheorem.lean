import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Keep
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Boundary

/-! top.drawings.strips.proof. A net of strips with prescribed points and arcs, disc charts and a triangulation by the flags of the cells. Both applications below use the instance with no prescribed objects. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripTheorem

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open Curves RadialCells Shared MatchEdges SheetDisc StripNet Assembly Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] [T2Space M]

variable [CompactSpace M]

def ChartStrip (T : Sheet M) (V : Set M) (C : T.s.Cuts) :=
  closure T.interior ⊆ T.c.source ∧
  T.c '' closure T.interior = T.s.region ∧
  ∃ e : Disc ℂ ≃ₜ closure T.interior, Boundary.Circle T V C e

lemma chart (T : Sheet M) (V : Set M) (C : T.s.Cuts) (d : RimCuts.Divides T V C) :
    ChartStrip T V C := by
  refine ⟨fun _ h => (loc _ ((closure_eq T).subset h)).1,?_,Boundary.circle T V C d⟩
  rw [closure_eq]
  exact Subset.antisymm (by rintro _ ⟨x,h,rfl⟩; exact (loc _ h).2)
    (fun z hz => ⟨_,⟨z,hz,rfl⟩,right_inv T.c (T.target hz)⟩)

/-- The input arcs are just sets, so choose one regular parametrization
per arc. The nonintersection hypothesis does not concern a curve and
a reparametrization of itself. -/
lemma curves {C : Set (Set M)} (f : C.Finite) (s : ∀ a ∈ C, Arcs.Arc (𝓡 2) a)
    (i : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Finite) :
    ∃ K : Set (Curve M), Atlas.Fine K ∧ ∀ a ∈ C, ∃ p ∈ K, p.trace = a := by
  have := f.to_subtype
  choose p hp using fun a : C => of_arc (s _ a.2)
  refine ⟨range p,⟨finite_range _,?_⟩,fun a ha => ⟨p ⟨a,ha⟩,mem_range_self _,hp _⟩⟩
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ ne
  rw [hp,hp]
  exact i _ a.2 _ b.2 (fun h => ne (congrArg p (Subtype.ext h)))

/-- The drawing, its faces and the exact boundary divisions are in A.
The vertices of the order complex are A.Id = corners + edges + faces.
The below relation is proper inclusion of a cell in another's closure.
Triangles includes the two actual edges of the realization for every
edge of the drawing. -/
theorem certificate (Z : Set M) (C : Set (Set M)) (fz : Z.Finite) (fc : C.Finite)
    (s : ∀ a ∈ C, Arcs.Arc (𝓡 2) a)
    (i : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Finite) :
    ∃ (ι : Type) (_ : Finite ι) (A : Net M ι) (_ : Fintype A.Id) (_ : LinearOrder A.Id),
      Z ⊆ A.V ∧ (∀ a ∈ C, ∃ E ⊆ A.E, a = ⋃₀ E) ∧
      (∀ x, x ∉ A.draw.lines ↔ ∃ k, x ∈ (A.T k).interior) ∧
      (∀ k, ChartStrip (A.T k) A.V (A.C k)) ∧ Triangulate.Triangles A := by
  obtain ⟨K,h,m⟩ := curves fc s i
  obtain ⟨G,ι,f,p,c,⟨B⟩⟩ := Keep.construct h fz
  let A := B.net
  have := A.fv.to_subtype
  have := A.fe.to_subtype
  let : Fintype A.Id := Fintype.ofFinite A.Id
  let : LinearOrder A.Id :=
    LinearOrder.lift' (Fintype.equivFin A.Id) (Fintype.equivFin A.Id).injective
  refine ⟨ι,f,A,inferInstance,inferInstance,p.trans B.have_marks,?_,?_,
    fun k => chart _ _ _ (A.cuts k),Triangulate.triangles A⟩
  · intro a ha
    obtain ⟨q,hq,rfl⟩ := m _ ha
    exact B.original q (c hq)
  · intro x
    exact ⟨A.complement,by rintro ⟨k,hk⟩; exact A.interior_off k hk⟩

theorem empty : Fans.Strips M ∧ TwoWinds.Strips M := by
  obtain ⟨_,_,A,_,_,_,_,_,_,h⟩ := certificate (M := M) ∅ ∅ finite_empty finite_empty
    (by simp) (by simp)
  exact Triangulate.consequences A h

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.StripTheorem

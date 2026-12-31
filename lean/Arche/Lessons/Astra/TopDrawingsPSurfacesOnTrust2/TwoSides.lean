import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.RayDegree
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.Outside
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.NoCrosscaps

/-! top.drawings.two-sides.proof. A compact submanifold is presented as the image of a compact smooth embedding. All parity and normal arguments are local on the surface, even for the empty surface. -/

noncomputable section
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.TwoSides

open Set Metric Filter Topology
open scoped Classical Manifold ContDiff RealInnerProductSpace
open Function Arche.Lessons.Manifolds Arche.Lessons.Manifolds.ChartFields
open RayDegree Parity Outside
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000


open Arche.Lessons.SurfaceWords Words Words.Gluing NormalForm SurfaceList
variable {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M]

/-- Step 1 through Step 4. D is extended by zero on the surface. The two
parts in each open neighbourhood are given in Parts, and Good includes
unit length, orthogonality and moving into the complement with D=0. -/
def Separation (F : M → Space) :=
  ∃ D : Space → ℕ, Counts F D ∧
    (∃ R : ℝ, 0 < R ∧ ∀ y, R ≤ ‖y‖ → y ∉ range F ∧ D y = 0) ∧
    Parts (range F) D ∧ ∃ ν : M → Space, Continuous ν ∧ ∀ p, Good F D p (ν p)

/-- Steps 5 and 6. The words of the projective plane and Klein bottle
are the first and second crosscap words. -/
def Handles (M : Type) [TopologicalSpace M] :=
  (ConnectedSpace M → ∃ g, Nonempty (M ≃ₜ Surface (S g))) ∧
  ∀ k : ℕ, 1 ≤ k → ¬ Nonempty (M ≃ₜ Surface (crosscaps k))

theorem certificate (A : Embedded M) : Separation A.F ∧ (Fans.Strips M → Handles M) := by
  let : T2Space M := A.emb.t2Space
  let : SecondCountableTopology M := A.emb.secondCountableTopology
  let : IsManifold (𝓡 2) 1 M := .of_le (n := ∞) (by simp)
  have sub : Submanifolds.IsSubmanifold 𝓘(ℝ,Space) 2 1 (range A.F) := by
    simpa [RayDegree.Space,Plane] using LocalForm.embedding_image A.smooth A.inj A.emb
  have C : Counts A.F A.D := ⟨A.binary,A.nearby,by intro y h u hu ht; exact A.count h hu ht⟩
  obtain ⟨ν,c,g⟩ := Outside.glue A.smooth A.inj C sub
  refine ⟨⟨A.D,C,A.away,Outside.parts A.smooth A.inj C sub,ν,c,g⟩,fun s => ?_⟩
  let H : StripFields.Immersion M Space := ⟨A.F,A.smooth,A.inj⟩
  let n : Orientation.Normal H := ⟨ν,c,fun p => (g p).1,fun p => (g p).2.1⟩
  refine ⟨fun _ => NoCrosscaps.handles n s,fun k hk e => ?_⟩
  obtain ⟨f⟩ := e
  have : Nonempty M := f.toEquiv.nonempty
  exact NoCrosscaps.excluded n s hk ⟨f⟩

end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust2.TwoSides

import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Nudge

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.FixedPair
noncomputable section

open Set MeasureTheory
open scoped Manifold ContDiff
open Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
open Fields Arcs Crossings

universe u v w

/-- One family for the surface. The two arcs are chosen before taking
the almost-everywhere quantifier on its parameters. -/
def ForSurfaces : Prop :=
  ∀ (E : Type u) (H : Type v) (M : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [IsManifold I 1 M]
    [I.Boundaryless] [T2Space M] [CompactSpace M] [SecondCountableTopology M],
    Module.finrank ℝ E = 2 →
    ∃ n : ℕ, ∃ h : Params n → M → M, ∃ r : ℝ, Nudge.Family I h r ∧
      ∀ A B : Set M, Arc I A → Arc I B →
        ∀ᵐ s ∂volume, s ∈ Metric.ball (0 : Params n) r →
          (h s '' B ∩ A).Finite ∧ ((h s '' B ∩ A).Nonempty → Cross I (h s) B A)

theorem cited : ForSurfaces.{u,v,w} := by
  intro E H M _ _ _ _ I _ _ _ _ _ _ _ _ dim
  obtain ⟨n,h,r,hf,_,position,_,_⟩ := Nudge.certificate.{u,0,0,0,v,w} (M := M) I
  refine ⟨n,h,r,hf,?_⟩
  intro A B ha hb
  let single (C : Set M) (hc : Arc I C) : Nudge.Drawing I M :=
    ⟨∅, {C}, finite_empty, finite_singleton _, by simpa using hc⟩
  filter_upwards [position dim (single A ha) (single B hb)] with s hpos
  intro hs
  obtain ⟨_,_,fin,cross⟩ := hpos hs
  refine ⟨?_,cross B (mem_singleton _) A (mem_singleton _)⟩
  simpa [Nudge.Drawing.lines, single] using fin

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust3.FixedPair

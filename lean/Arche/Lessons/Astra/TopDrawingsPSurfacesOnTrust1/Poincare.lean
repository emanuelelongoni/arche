import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Wind

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Poincare
noncomputable section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
open Set Filter IsManifold
open scoped Manifold ContDiff Topology RealInnerProductSpace Classical
open Arche.Lessons.Manifolds.ChartFields Arche.Lessons.VectorFields.ZeroIndex
open Arche.Lessons.ManifoldForms.Descend Arche.Lessons.ManifoldForms.Index
open Arche.Lessons.SurfaceWords Words Words.Gluing Realisation Complexes NormalForm SurfaceList
open LocalIndex (transport)
variable {M : Type} [TopologicalSpace M] [ChartedSpace LocalIndex.V M]
  [IsManifold (𝓡 2) ∞ M] [IsManifold (𝓡 2) 1 M] [T2Space M]
  [CompactSpace M] [SecondCountableTopology M] {f : M → ℝ}
  {X : Fields.Field (𝓡 2) M} {p : M}
open Wind

theorem height :
    ∃ Y : Fields.Field (𝓡 2) M, Sm Y ∧ (zeros Y).Finite ∧ total Y = Smooth.chi ℚ M := by
  obtain ⟨f,hf,fin,good⟩ := Morse.compact (𝓡 2) M
  obtain ⟨k,hk⟩ := Extrema.indices hf good
  obtain ⟨Y,hY,ze,ind⟩ := comparison hf fin
  have fy : (zeros Y).Finite := ze.symm ▸ (show {p | Crit (𝓡 2) f p}.Finite from fin)
  refine ⟨Y,hY,fy,?_⟩
  have cnt : counts f k = Smooth.chi ℚ M :=
    (((Arche.Lessons.ManifoldForms.Handle.certificate hf).2.2 k hk).2.2 ℚ).2.2
  rw [← cnt, ← regroup hf hk fin (value Y) (fun p _ => ind p), total, dite_eq_left fy]
  congr 1
  ext
  simp [ze]
  exact fin.mem_toFinset.symm

theorem formula (tw : TwoWinds M) (hX : ContinuousField X) (fin : (zeros X).Finite) :
    total X = Smooth.chi ℚ M := by
  obtain ⟨Y,hY,fy,hy⟩ := height (M := M)
  exact (tw X Y hX (cont hY) fin fy).trans hy

theorem certificate :
    (TwoWinds M → ∀ X : Fields.Field (𝓡 2) M, ContinuousField X → (zeros X).Finite →
      (∀ p ∈ zeros X, AtPoint X p (value X p)) ∧ total X = Smooth.chi ℚ M ∧
        ∀ A : Smooth.Net M, total X = A.count) ∧
    (∃ Y : Fields.Field (𝓡 2) M, Sm Y ∧ (zeros Y).Finite) ∧
    (∀ [ConnectedSpace M], TwoWinds M → Smooth.Strips M →
      ∀ X : Fields.Field (𝓡 2) M, ContinuousField X → zeros X = ∅ →
        Nonempty (M ≃ₜ Surface (S 1)) ∨ Nonempty (M ≃ₜ Surface (crosscaps 2))) := by
  refine ⟨fun tw X hX fin => ⟨fun p _ => value_spec hX fin p,formula tw hX fin,
    fun A => (formula tw hX fin).trans (Smooth.count ℚ A).symm⟩,?_,?_⟩
  · obtain ⟨Y,hY,fy,_⟩ := height (M := M)
    exact ⟨Y,hY,fy⟩
  · intro _ tw strips X hX hz
    apply Smooth.zero_of_strips strips
    rw [← formula tw hX (hz.symm ▸ finite_empty)]
    simp [total,hz]


end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Poincare

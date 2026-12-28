import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Poincare

set_option autoImplicit false
namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Landscape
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
variable (tw : TwoWinds M) (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f)
include tw hf

theorem finite_case (fin : {p | Crit (𝓡 2) f p}.Finite) :
    ∃ i : M → ℤ, (∀ p, Crit (𝓡 2) f p → ∀ c : Chart (𝓡 2) M LocalIndex.V, p ∈ c.source →
      ∀ n : ℤ, partialIndex f p c n ↔ n = i p) ∧
      ∑ p ∈ fin.toFinset, i p = Smooth.chi ℚ M := by
  obtain ⟨Y,hY,ze,ind⟩ := comparison hf fin
  have fy : (zeros Y).Finite := ze.symm ▸ fin
  refine ⟨value Y,fun p _ => ind p,?_⟩
  rw [← Poincare.formula tw (cont hY) fy,total,dite_eq_left fy]
  congr 1
  ext
  simp [ze]

def balance (f : M → ℝ) (k : M → ℕ) : ℤ :=
  (number f k 0 : ℤ) - number f k 1 + number f k 2

theorem certificate :
    (Morse.allGood (𝓡 2) f → ∃ k : M → ℕ, ∀ p, Crit (𝓡 2) f p → Nondeg (m := 2) f p (k p)) ∧
    (∀ k : M → ℕ, (∀ p, Crit (𝓡 2) f p → Nondeg (m := 2) f p (k p)) →
      {p | Crit (𝓡 2) f p}.Finite ∧ balance f k = Smooth.chi ℚ M ∧
      (∀ A : Smooth.Net M, balance f k = A.count) ∧
      (∀ [ConnectedSpace M], (∀ g, (M ≃ₜ Surface (S g)) → 2*g ≤ number f k 1) ∧
        ∀ j ≥ 1, (M ≃ₜ Surface (crosscaps j)) → j ≤ number f k 1)) ∧
    ∀ fin : {p | Crit (𝓡 2) f p}.Finite,
      ∃ i : M → ℤ, (∀ p, Crit (𝓡 2) f p → ∀ c : Chart (𝓡 2) M LocalIndex.V, p ∈ c.source →
        ∀ n : ℤ, partialIndex f p c n ↔ n = i p) ∧ ∑ p ∈ fin.toFinset, i p = Smooth.chi ℚ M := by
  refine ⟨Extrema.indices hf,fun k hk => ?_,finite_case tw hf⟩
  have fin := ((Arche.Lessons.ManifoldForms.Handle.certificate hf).2.2 k hk).1
  obtain ⟨i,hi,hs⟩ := finite_case tw hf fin
  rw [regroup hf hk fin i hi] at hs
  have eq : balance f k = Smooth.chi ℚ M := by
    rw [← hs, balance, counts]
    simp [Finset.sum_range_succ]
    ring
  refine ⟨fin,eq,fun A => eq.trans (Smooth.count ℚ A).symm,?_⟩
  intro _
  have pos (n : ℕ) (ex : ∃ p, Crit (𝓡 2) f p ∧ k p = n) : 0 < number f k n := by
    let _ : Finite {p // Crit (𝓡 2) f p ∧ k p = n} :=
      (fin.subset (show {p | Crit (𝓡 2) f p ∧ k p = n} ⊆ _ from fun _ h => h.1)).to_subtype
    let _ : Nonempty {p // Crit (𝓡 2) f p ∧ k p = n} := nonempty_subtype.mpr ex
    exact Nat.card_pos
  obtain ⟨a,b⟩ := Extrema.extrema hf hk
  have pits := pos 0 a
  have peaks := pos 2 b
  unfold balance at eq
  constructor
  · intro g e
    rw [Smooth.orientable ℚ g e] at eq
    omega
  · intro j hj e
    rw [Smooth.nonorientable ℚ hj e] at eq
    omega


end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1.Landscape

import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Balance
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Classify
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Glued
import Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Examples
import Arche.Lessons.SurfaceWords.FalseCharacteristic

namespace Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Passes
noncomputable section

open Set
open scoped Manifold ContDiff
open Arche.Lessons.ManifoldForms.Descend Arche.Lessons.ManifoldForms.Index
open Arche.Lessons.ManifoldForms.Lower (V)
open Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust1
open Arche.Lessons.SurfaceWords Words NormalForm SurfaceList
open Arche.Lessons.VectorFields
open Shared Models Examples

theorem torus_model : Nonempty ((T × T) ≃ₜ Surface (S 1)) := Glued.plain

theorem klein_model : Nonempty (FalseField.M ≃ₜ Surface (crosscaps 2)) := by
  obtain ⟨e⟩ := Glued.twisted
  have h : Nonempty (Surface (Glued.word true) ≃ₜ Surface (crosscaps 2)) :=
    FalseCharacteristic.witness.{0,0}.2.1.2.2.2.2.2.2.2.2.2
  exact h.map e.trans

/-- Identify the unknown surface. Only here is the cited triangulation
of strips (b) needed. The index equation has already been proved. -/
theorem identify {M : Type} [TopologicalSpace M] [ChartedSpace (V 2) M] [ConnectedSpace M]
    (tri : Smooth.Strips M) (p s q : ℕ) (hp : 0 < p) (hq : 0 < q)
    (eq : (p : ℤ) - s + q = Smooth.chi ℚ M) :
    (p = 1 → q = 1 → s = 3 → Nonempty (M ≃ₜ Surface (crosscaps 3))) ∧
    (p = 1 → q = 1 → s = 2 →
      Nonempty (M ≃ₜ Surface (S 1)) ∨ Nonempty (M ≃ₜ Surface (crosscaps 2))) := by
  obtain ⟨i,⟨e⟩,_⟩ := Smooth.certificate.1 M tri
  have hw : IsWord (Smooth.model i) := by
    rcases i with g | ⟨k,hk⟩
    · exact isWord_S g
    · exact isWord_crosscaps hk
  have hwEq := eq.trans ((Smooth.invariant ℚ e).trans (Smooth.word_value ℚ hw))
  obtain ⟨_,b,c,_⟩ := Classify.counts (Smooth.model i) hw p s q hp hq hwEq
  exact ⟨fun a d t => (b a d t).map e.trans,
    fun a d t => (c a d t).imp (fun h => h.map e.trans) (fun h => h.map e.trans)⟩

/-- The four answers for every smooth landscape. The critical sets
are intrinsic, independently of the charts chosen for their Hessians. -/
def Answers {M : Type} [TopologicalSpace M] [ChartedSpace (V 2) M] (f : M → ℝ)
    (k : M → ℕ) : Prop :=
  {x | Crit (𝓡 2) f x}.Finite ∧
  (∀ n, points f k n = {x | Nondeg (m := 2) f x n}) ∧
  0 < number f k 0 ∧ 0 < number f k 2 ∧
  (number f k 0 : ℤ) - number f k 1 + number f k 2 = Smooth.chi ℚ M ∧
  ((Nonempty (M ≃ₜ Surface (S 1)) ∨ Nonempty (M ≃ₜ (T × T))) →
    number f k 0 = 2 → number f k 2 = 1 → number f k 1 = 3) ∧
  (Smooth.Strips M → Counts f k 1 3 1 → Nonempty (M ≃ₜ Surface (crosscaps 3))) ∧
  (Smooth.Strips M → Counts f k 1 2 1 →
    Nonempty (M ≃ₜ Surface (S 1)) ∨ Nonempty (M ≃ₜ Surface (crosscaps 2))) ∧
  (Nonempty (M ≃ₜ Surface (crosscaps 1)) → 1 ≤ number f k 1) ∧
  (Nonempty (M ≃ₜ Surface (S 0)) → number f k 1 + 2 = number f k 0 + number f k 2)

theorem general {M : Type} [TopologicalSpace M] [ChartedSpace (V 2) M] [IsManifold (𝓡 2) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [SecondCountableTopology M]
    {f : M → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f) {k : M → ℕ} (hk : Indices f k) :
    Answers f k := by
  obtain ⟨fin,hp,hq,eq⟩ := Balance.equation hf hk
  refine ⟨fin,Balance.intrinsic hf hk,hp,hq,eq,?_,?_,?_,?_,?_⟩
  · intro h p q
    obtain ⟨e⟩ : Nonempty (M ≃ₜ Surface (S 1)) :=
      h.elim id fun a => a.elim fun b => torus_model.map b.trans
    have := Smooth.orientable ℚ 1 e
    omega
  · rintro tri ⟨p,s,q⟩
    exact (identify tri _ _ _ hp hq eq).1 p q s
  · rintro tri ⟨p,s,q⟩
    exact (identify tri _ _ _ hp hq eq).2 p q s
  · rintro ⟨e⟩
    have := Smooth.nonorientable ℚ le_rfl e
    omega
  · rintro ⟨e⟩
    have := Smooth.orientable ℚ 0 e
    omega

/-- x.top.drawings.passes.solution. Both alternatives in (c) occur,
on different surfaces, with the specified cosine sum as height. -/
theorem certificate :
    (∀ (M : Type) [TopologicalSpace M] [ChartedSpace (V 2) M] [IsManifold (𝓡 2) ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] [SecondCountableTopology M]
      (f : M → ℝ), ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f →
        (Morse.allGood (𝓡 2) f → ∃ k, Indices f k) ∧
        ∀ k, Indices f k → Answers f k) ∧
    Nonempty ((T × T) ≃ₜ Surface (S 1)) ∧ Nonempty (FalseField.M ≃ₜ Surface (crosscaps 2)) ∧
    IsEmpty (Surface (S 1) ≃ₜ Surface (crosscaps 2)) ∧
    Example torus ∧ Example FalseField.q := by
  obtain ⟨_,_,_,_,different⟩ := SurfaceList.classification.{0,0} |>.2.2.2
  refine ⟨?_,torus_model,klein_model,different 1 2 (by decide),both_examples⟩
  intro M _ _ _ _ _ _ _ f hf
  exact ⟨Extrema.indices hf,fun _ => general hf⟩

end
end Arche.Lessons.Astra.TopDrawingsPSurfacesOnTrust4.Passes

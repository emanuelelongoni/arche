import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Linear
import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Partials
import Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Remarks

namespace Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Continuation
noncomputable section
open _root_.MeasureTheory Set Filter Topology Function Metric
open Arche.Lessons.Contractions.Gronwall
open Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Shared

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a c s t : ℝ} {b ω : WithTop ℝ} {U K : Set E} {F : ℝ × E → E} {p : E}
  {x y : ℝ → E} {S : Set ℝ}

/-- Parts (a), (b), (c) and the coordinate regularity criterion. The time
type includes infinity. A maximal solution dominates all admissible
intervals, with or without a last point. -/
theorem continuation (ab : (a : WithTop ℝ) < b) :
    (∀ U : Set E, ∀ F, Law a b U F → ∀ p ∈ U,
      (∃ ω x, Maximal F U a b p ω x ∧
        ∀ v y, Maximal F U a b p v y → ω = v ∧ EqOn y x (span a ω)) ∧
      (∀ ω x, Maximal F U a b p ω x →
        (ω < b → ∀ K ⊆ U, IsCompact K →
          ∃ s ∈ span a ω, ∀ t ∈ span a ω, s < t → x t ∉ K) ∧
        (∀ K ⊆ U, IsCompact K → MapsTo x (span a ω) K → ω = b))) ∧
    (∀ (A : ℝ → E →L[ℝ] E) (g : ℝ → E), ContinuousOn A (span a b) →
      ContinuousOn g (span a b) → ∀ p, UniqueOn (affine A g) a p (span a b)) ∧
    (∀ (U : Set E) (F : ℝ × E → E), IsOpen U → ContinuousOn F (span a b ×ˢ U) →
      ∀ (ι : Type) [Fintype ι] (e : Module.Basis ι ℝ E) (D : ι → ℝ × E → E),
        (∀ i, ContinuousOn (D i) (span a b ×ˢ U)) →
        (∀ i t, t ∈ span a b → ∀ u ∈ U,
          HasLineDerivAt ℝ (fun z => F (t,z)) (D i (t,u)) u (e i)) → Law a b U F) := by
  refine ⟨?_,fun _ _ ca cg p => Linear.global ab ca cg p,?_⟩
  · intro U F h p hp
    obtain ⟨ω,x,m⟩ := Longest.longest h hp
    refine ⟨⟨ω,x,m,fun _ _ n => Longest.only m n⟩,?_⟩
    exact fun _ _ n => ⟨fun early _ sub k => Escape.leaves h n early k sub,
      fun _ sub k stay => Escape.stays h n k sub stay⟩
  · intro U F op cf ι _ e D cd der
    exact Partials.ofPartials ab op cf e cd der
end
end Arche.Lessons.Astra.AnaContractionOSmallGapsAnalysis1.Continuation


import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Groups
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Resize
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Bridge
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Base
import Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Point
import Mathlib
namespace Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Existence
open Arche.Lessons.RiemannSurfaces.Shared Arche.Lessons.RiemannSurfaces.Functions
open Arche.Lessons.RiemannSurfaces.PuncturesUnique Arche.Lessons.Coverings.Deck
open scoped Manifold ContDiff Topology IntermediateField

variable {X E : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X] [TopologicalSpace E] [ConnectedSpace E]
  {S : Set (OnePoint ℂ)} {p : E → ↥Sᶜ} {ι : E → X} {f : X → OnePoint ℂ}
  {d : ℕ}

theorem covering (sep : Riemann.Separation X)
    (hS : S.Finite) (hp : IsCoveringMap p) (h : Filled p ι f)
    (fin : ∀ y, Finite (p ⁻¹' {y})) (card : ∀ y, Nat.card (p ⁻¹' {y}) = d) :
    let φ := Shared.pull (toC ∘ f) (mero_toC h.holo) (Extend.cof h fin)
    let u := Shared.mk _ (mero_toC h.holo)
    letI := (φ.comp (RatFunc.C : ℂ →+* RatFunc ℂ)).toAlgebra
    letI := φ.toAlgebra
    Function.Injective φ ∧ φ RatFunc.X = u ∧
      (∀ c, φ (RatFunc.C c) = Shared.mk (fun _ => c) (fun _ => MeromorphicAt.const c _)) ∧
      (Set.range φ = (ℂ⟮u⟯ : Set (Shared.M X)) ∧ Nonempty (RatFunc ℂ ≃ₐ[ℂ] ℂ⟮u⟯)) ∧
      FiniteDimensional (RatFunc ℂ) (Shared.M X) ∧ Module.finrank (RatFunc ℂ) (Shared.M X) = d ∧
      (∀ b : ↥Sᶜ, ∀ x : Fib p b, (∀ y : Fib p b, ∃ a, move a x = y) →
        IsGalois (RatFunc ℂ) (Shared.M X) ∧ Nonempty (Gal(Shared.M X / RatFunc ℂ) ≃* deck p)) := by
  obtain ⟨inj,t,c,rest⟩ := Riemann.consequence hS hp h fin card sep
  exact ⟨inj,t,c,Base.generated _ _ t,rest⟩

/-- Riemann's theorem and the two consequences for every completed covering. -/
theorem certificate (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [T2Space X] [ConnectedSpace X] [CompactSpace X] :
    Riemann.Separation X ∧
    ∀ {E : Type*} [TopologicalSpace E] [ConnectedSpace E]
      {S : Set (OnePoint ℂ)} {p : E → ↥Sᶜ} {ι : E → X} {f : X → OnePoint ℂ}
      {d : ℕ}, S.Finite → IsCoveringMap p → ∀ (h : Filled p ι f)
      (fin : ∀ y, Finite (p ⁻¹' {y})), (∀ y, Nat.card (p ⁻¹' {y}) = d) →
    let φ := Shared.pull (toC ∘ f) (mero_toC h.holo) (Extend.cof h fin)
    let u := Shared.mk _ (mero_toC h.holo)
    letI := (φ.comp (RatFunc.C : ℂ →+* RatFunc ℂ)).toAlgebra
    letI := φ.toAlgebra
    Function.Injective φ ∧ φ RatFunc.X = u ∧
      (∀ c, φ (RatFunc.C c) = Shared.mk (fun _ => c) (fun _ => MeromorphicAt.const c _)) ∧
      (Set.range φ = (ℂ⟮u⟯ : Set (Shared.M X)) ∧ Nonempty (RatFunc ℂ ≃ₐ[ℂ] ℂ⟮u⟯)) ∧
      FiniteDimensional (RatFunc ℂ) (Shared.M X) ∧ Module.finrank (RatFunc ℂ) (Shared.M X) = d ∧
      (∀ b : ↥Sᶜ, ∀ x : Fib p b, (∀ y : Fib p b, ∃ a, move a x = y) →
        IsGalois (RatFunc ℂ) (Shared.M X) ∧ Nonempty (Gal(Shared.M X / RatFunc ℂ) ≃* deck p)) := by
  have sep : Riemann.Separation X := Resize.certificate Point.quoted
  refine ⟨sep, ?_⟩
  intro E _ _ S p ι f d hS hp h fin card
  exact covering sep hS hp h fin card
end Arche.Lessons.Astra.FldParametersLMissingAlgebra1.Existence

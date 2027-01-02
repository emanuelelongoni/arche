import Arche.Lessons.Astra.ClaimsDevTopFiltersFirstCountableALampForEveryNumber1.Finite
import Arche.Lessons.Astra.ClaimsDevTopFiltersFirstCountableALampForEveryNumber1.Infinite
import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevTopFiltersFirstCountableALampForEveryNumber1.Bidual
open Module

theorem certificate (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    (∀ (Φ : Dual K (Dual K V)) (k : ℕ) (f : Fin k → Dual K V),
      ∃ v : V, ∀ i, f i v = Φ (f i)) ∧
    (¬FiniteDimensional K V → ∃ Φ : Dual K (Dual K V),
      ∀ v : V, ∃ f : Dual K V, Φ f ≠ f v) :=
  ⟨fun Φ _ f => Finite.interpolate Φ f, Infinite.missing⟩
end Arche.Lessons.Astra.ClaimsDevTopFiltersFirstCountableALampForEveryNumber1.Bidual

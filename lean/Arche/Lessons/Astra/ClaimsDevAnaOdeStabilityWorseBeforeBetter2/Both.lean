import Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter2.Bounded
import Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter2.Examples

namespace Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter2.Both
open Matrix Bounded

theorem classify : Examples.Claim ∧
    (∀ {n : ℕ} [NeZero n] (A P : Mat n),
    (∀ v, v ≠ 0 → 0 < form P v) →
    (∀ x, solution A x → AntitoneOn (fun t => form P (x t)) (Set.Ici 0)) →
    (∀ x, solution A x → bounded x) ∧
    (∀ z : ℂ, ∀ v : Fin n → ℂ, v ≠ 0 → A.map Complex.ofReal *ᵥ v = z • v → z.re ≤ 0)) :=
  ⟨Examples.examples, fun A P => never_rises A P⟩

end Arche.Lessons.Astra.ClaimsDevAnaOdeStabilityWorseBeforeBetter2.Both

import Mathlib

namespace Trial

open Polynomial IntermediateField

/-- Equations `x^5-7=0`, `x^5-5x=0` and `x^6-3x^3+1=0` are solvable by radicals over `ℚ`;
`x^5-10x+5=0` is not. The Galois groups of the first three polynomials are solvable.
Options 0,1,2 of the drill are therefore true and option 3 is false. -/
theorem main :
    (∀ α : ℂ, aeval α (X ^ 5 - C (7 : ℚ)) = 0 → α ∈ solvableByRad ℚ ℂ) ∧
    (∀ α : ℂ, aeval α (X ^ 5 - 5 • (X : ℚ[X])) = 0 → α ∈ solvableByRad ℚ ℂ) ∧
    (∀ α : ℂ, aeval α (X ^ 6 - 3 • (X : ℚ[X]) ^ 3 + 1) = 0 →
      α ∈ solvableByRad ℚ ℂ) ∧
    (∀ α : ℂ, aeval α (X ^ 5 - C (10 : ℚ) * X + C 5) = 0 →
      α ∉ solvableByRad ℚ ℂ) ∧
    Group.IsSolvable (X ^ 5 - C (7 : ℚ)).Gal ∧
    Group.IsSolvable (X ^ 5 - 5 • (X : ℚ[X])).Gal ∧
    Group.IsSolvable (X ^ 6 - 3 • (X : ℚ[X]) ^ 3 + 1).Gal ∧
    ¬(∀ α : ℂ, aeval α (X ^ 5 - C (10 : ℚ) * X + C 5) = 0 →
      α ∈ solvableByRad ℚ ℂ) := by
  sorry

end Trial

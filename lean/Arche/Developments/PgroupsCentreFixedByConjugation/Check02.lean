import Mathlib.Algebra.IsPrimePow

namespace Arche.Developments.PgroupsCentreFixedByConjugation.Check02

-- IsPrimePow requires a strictly positive exponent.
theorem certificate :
    IsPrimePow (7 : ℕ) ∧ ¬ IsPrimePow (6 : ℕ) ∧ IsPrimePow (8 : ℕ) ∧
    ¬ IsPrimePow (1 : ℕ) ∧ ¬ IsPrimePow (6 : ℕ) ∧ IsPrimePow (27 : ℕ) ∧
    ¬ IsPrimePow (12 : ℕ) := by decide +kernel

#print axioms certificate

end Arche.Developments.PgroupsCentreFixedByConjugation.Check02

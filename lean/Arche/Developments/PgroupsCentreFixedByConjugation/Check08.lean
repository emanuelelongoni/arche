import Mathlib.Data.List.Basic

namespace Arche.Developments.PgroupsCentreFixedByConjugation.Check08

def row (sizes : List ℕ) :=
  ((sizes.filter fun k => k > 1 ∧ ¬ 2 ∣ k).length,
   (sizes.filter fun k => k > 1 ∧ ¬ 3 ∣ k).length)

theorem certificate : row [1,2,3] = (1,1) ∧ row [1,3,4,4] = (1,2) := by decide

#print axioms certificate

end Arche.Developments.PgroupsCentreFixedByConjugation.Check08

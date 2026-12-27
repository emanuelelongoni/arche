import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevChemShapesThirdChangeThreeBottles2.Bottles
abbrev I := Fin 3
-- In order, neighbours, one between, opposite.
def possible : I → ℕ := ![2,3,1]
def reports : Fin 5 → I → ℕ :=
  ![![2,2,1],![3,2,1],![3,1,1],![2,1,1],![1,3,2]]

def fits (i : Fin 5) (p : Equiv.Perm I) := ∀ b, reports i b ≤ possible (p b)
instance (i : Fin 5) (p : Equiv.Perm I) : Decidable (fits i p) := by unfold fits; infer_instance
def assignments (i : Fin 5) := Finset.univ.filter (fits i)

theorem certificate :
    (∀ i, (assignments i).card = (![2,1,2,4,1] : Fin 5 → ℕ) i) ∧
    (∀ i, (assignments i).card = 1 ↔ i = 1 ∨ i = 4) ∧
    (∀ p, fits 1 p ↔ ∀ b, p b = (![1,0,2] : I → I) b) ∧
    (∀ p, fits 4 p ↔ ∀ b, p b = (![2,1,0] : I → I) b) := by
  unfold assignments
  decide +kernel
end Arche.Lessons.Astra.ClaimsDevChemShapesThirdChangeThreeBottles2.Bottles

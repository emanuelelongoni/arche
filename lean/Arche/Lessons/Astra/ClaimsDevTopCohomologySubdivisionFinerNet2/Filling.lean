import Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet2.Chains
import Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet2.Ring
namespace Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet2.Filling
open Arche.Lessons.Simplicial.Chains Arche.Lessons.SimplicialCohomology.Shared
open Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet2.Ring
noncomputable section

theorem certificate :
    (∀ {V : Type} [Finite V] [DecidableEq V] (L : Complex V) (p : V),
      (∀ s ∈ L.faces, insert p s ∈ L.faces) → ∀ n : ℕ, 1 ≤ n →
      ∀ c : E ℤ V, c ∈ Z ℤ L false (n+1) →
      vtx ℤ p * c ∈ C ℤ L (n+2) ∧ d ℤ (vtx ℤ p * c) = c ∧ c ∈ B ℤ L false (n+1)) ∧
    (∀ a b : V, ({a,b} : Finset V) ∈ ringK.faces) ∧
    Nat.card (Face ringK 1) = 3 ∧ Nat.card (Face ringK 2) = 3 ∧
    trip.val ∉ (chains ℤ ringK).B 1 := by
  refine ⟨fun L p => Chains.fill L p,?_,?_,?_,?_⟩
  · change ∀ a b : Fin 3, ({a,b} : Finset (Fin 3)).card ≤ 2
    decide
  · change Nat.card {s : Finset (Fin 3) // s.card ≤ 2 ∧ s.card = 1} = 3
    rw [Nat.card_eq_fintype_card]
    decide
  · change Nat.card {s : Finset (Fin 3) // s.card ≤ 2 ∧ s.card = 2} = 3
    rw [Nat.card_eq_fintype_card]
    decide
  · intro h
    have he := (Cx.hcl_zero trip).mpr h
    exact action.2 (by rw [he,map_zero])
end
end Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet2.Filling

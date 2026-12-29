import Arche.Lessons.Astra.LevelsAboveTreatises.GroupsBack

namespace Arche.Lessons.Astra.LevelsAboveTreatises.GroupsSylow
open Arche.Lessons.Astra.LevelsAboveTreatises.GroupsBack
open Equiv
open scoped Pointwise

abbrev S := Perm (Fin 4)

theorem subgroups :
    Nat.card {H : Subgroup S // Nat.card H = 8} = 3 ∧
    Nat.card {H : Subgroup S // Nat.card H = 3} = 4 ∧
    ∀ n : ℕ, n = 8 ∨ n = 3 → ∀ H K : Subgroup S, Nat.card H = n → Nat.card K = n →
      ∃ g : S, MulAut.conj g • H = K := by
  refine ⟨(Nat.card_congr (Equiv.ofBijective _ blocksAll).symm).trans (Nat.card_fin 3),
    (Nat.card_congr (Equiv.ofBijective _ points).symm).trans (Nat.card_fin 4), ?_⟩
  rintro n (rfl | rfl)
  · exact conjugate 2 8 power8
  · exact conjugate 3 3 power3

end Arche.Lessons.Astra.LevelsAboveTreatises.GroupsSylow

import Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Shared

namespace Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Rows
open Shared

theorem transfer {n : ℕ} {ι : Type*} [Finite ι] (L : ι → Model n)
    (all : ∀ M : Model n, ∃ i, Nonempty (M.carrier ≃* (L i).carrier))
    (sep : ∀ i j, Nonempty ((L i).carrier ≃* (L j).carrier) → i = j) :
    gnu n = Nat.card ι := by
  apply Nat.card_congr
  apply Equiv.symm
  refine Equiv.ofBijective (fun i => Quotient.mk (iso n) (L i)) ⟨?_, ?_⟩
  · exact fun i j hij => sep i j (Quotient.exact hij)
  · intro c
    induction c using Quotient.inductionOn with
    | _ M =>
      obtain ⟨i, ⟨e⟩⟩ := all M
      exact ⟨i, Quotient.sound ⟨e.symm⟩⟩

end Arche.Lessons.Astra.ClassificationOrdersToAndCounting1.Rows

import Arche.Lessons.Undecidable.Halting

namespace Arche.Lessons.Astra.LogicProceduresComputation3.Rows
open Arche.Lessons.Undecidable.Halting

/-- None of the three hypotheses gives a uniform algorithm. -/
theorem certificate :
    (∃ S : ℕ → Set ℕ, (∀ n, DecSet (S n)) ∧
      ¬ ComputablePred (fun p : ℕ × ℕ => p.2 ∈ S p.1)) ∧
    (∃ S : ℕ → Set ℕ, (∀ n, DecSet (S n)) ∧ ¬ DecSet (⋃ n, S n)) ∧
    (∃ f : ℕ → ℕ, ¬ Computable f ∧
      ∀ N : ℕ, ∃ g : ℕ → ℕ, Computable g ∧ ∀ x ≤ N, g x = f x) := by
  classical
  refine ⟨⟨fun n => {_x : ℕ | K n}, ?_, ?_⟩,
    ⟨fun n => {x | x = n ∧ K n}, ?_, ?_⟩,
    ⟨fun x => if K x then 1 else 0, ?_, ?_⟩⟩
  · intro n
    by_cases h : K n
    · simpa [h, DecSet] using counterexample.1
    · simpa [h] using finiteDec ∅ Set.finite_empty
  · rintro ⟨d,h⟩
    exact diagonal ⟨fun x => d (x,0), h.comp (Computable.id.pair (Computable.const 0))⟩
  · intro n
    exact finiteDec _ ((Set.finite_singleton n).subset fun _ h => h.1)
  · intro h
    exact diagonal (ComputablePred.of_eq h (by intro x; simp))
  · intro h
    apply diagonal
    have e := (Primrec.eq.decide.to_comp.comp h (Computable.const 1)).computablePred
    exact e.of_eq (by intro x; by_cases hx : K x <;> simp [hx])
  · intro N
    let A : Set ℕ := {x | x ≤ N ∧ K x}
    have ha := finiteDec A ((Set.finite_Iic N).subset fun _ h => h.1)
    refine ⟨fun x => if x ∈ A then 1 else 0,
      ComputablePred.ite (Computable.const 1) (Computable.const 0) ha, ?_⟩
    intro x hx
    simp [A,hx]

end Arche.Lessons.Astra.LogicProceduresComputation3.Rows

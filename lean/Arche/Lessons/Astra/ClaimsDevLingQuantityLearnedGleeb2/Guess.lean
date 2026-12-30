import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityLearnedGleeb2.Guess

open Finset

/-- At each question, true records a right answer and false a wrong one. -/
abbrev Pattern := Fin 5 → Bool

def score (p : Pattern) := (univ.filter fun i => p i = true).card

theorem certificate :
    Fintype.card Pattern = 32 ∧
    (univ.filter fun p => score p = 5).card = 1 ∧
    (univ.filter fun p => score p = 4).card = 5 ∧
    (univ.filter fun p => 4 ≤ score p).card = 6 ∧
    (∀ i : Fin 5, score (fun j => decide (j ≠ i)) = 4) ∧
    ((univ.filter fun p => 4 ≤ score p).card : ℚ) / Fintype.card Pattern =
      1 / 5 - 1 / 80 := by
  have h : Fintype.card Pattern = 32 := by simp [Pattern]
  have k : (univ.filter fun p => 4 ≤ score p).card = 6 := by decide
  refine ⟨h, by decide, by decide, k, by decide, ?_⟩
  norm_num [h, k]

end Arche.Lessons.Astra.ClaimsDevLingQuantityLearnedGleeb2.Guess

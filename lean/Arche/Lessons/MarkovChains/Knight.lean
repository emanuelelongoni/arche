import Mathlib

namespace Arche.Lessons.MarkovChains.Knight

open Finset
abbrev Square := Fin 8 × Fin 8
def moves : Fin 8 → ℤ × ℤ :=
  ![(2,1),(2,-1),(-2,1),(-2,-1),(1,2),(1,-2),(-1,2),(-1,-2)]

def fits (d : ℤ) (x : Fin 8) : Bool :=
  decide (0 ≤ (x.val : ℤ) + d ∧ (x.val : ℤ) + d < 8)

def sources (i : Fin 8) : Finset Square :=
  (univ.filter (fun x => fits (moves i).1 x = true)) ×ˢ (univ.filter (fun x => fits (moves i).2 x = true))

def degree (s : Square) := ∑ i, if s ∈ sources i then 1 else 0

lemma perMove (i : Fin 8) : (sources i).card = 42 := by
  unfold sources
  rw [card_product]
  fin_cases i <;> decide

lemma total : ∑ s, degree s = 336 := by
  unfold degree
  rw [sum_comm]
  have count (i : Fin 8) : (∑ s : Square, if s ∈ sources i then 1 else 0 : ℕ) = 42 := by
    simpa using perMove i
  simp only [count]
  norm_num

-- The stationary law of the graph walk and Kac's identity are the cited inputs.
/-- x.prob.chains.knight.solution -/
theorem corner (p T : Square → ℝ)
    (walk : ∀ s, p s = (degree s : ℝ) / ↑(∑ x, degree x))
    (kac : ∀ s, p s = 1 / T s)
    (s : Square) (x : s.1 = 0 ∨ s.1 = 7) (y : s.2 = 0 ∨ s.2 = 7) :
    T s = 168 := by
  have formula : 1 / T s = (degree s : ℝ) / ↑(∑ z, degree z) := (kac s).symm.trans (walk s)
  have two : degree s = 2 := by
    rcases s with ⟨i,j⟩
    change i = 0 ∨ i = 7 at x
    change j = 0 ∨ j = 7 at y
    rcases x with rfl|rfl <;> rcases y with rfl|rfl <;> decide
  rw [total,two] at formula
  have e := congrArg (fun z : ℝ => z⁻¹) formula
  norm_num at e
  linarith

end Arche.Lessons.MarkovChains.Knight

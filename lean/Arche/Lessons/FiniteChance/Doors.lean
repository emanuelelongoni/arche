import Mathlib
import Arche.Lessons.FiniteChance.Bayes

noncomputable section
namespace Arche.Lessons.FiniteChance.Doors
open Finset Arche.Lessons.FiniteChance.Space

open Arche.Lessons.FiniteChance.Bayes
-- First coordinate is the prize (zero based), second a fair coin.
abbrev Outcome := Fin 3 × Bool
def p := uniform Outcome
def prize (j : Fin 3) (w : Outcome) := w.1 = j
def observed (aware : Bool) (w : Outcome) :=
  w.1 ≠ 2 ∧ (if aware && w.1 == 1 then true else w.2) = true

lemma prior (j) : P p (prize j) = 1/3 := by
  fin_cases j <;> norm_num [p,P,E,uniform,Fintype.sum_prod_type,Fin.sum_univ_succ,
    Fintype.sum_bool,prize,Fintype.card_prod]

lemma posterior (aware : Bool) (r : ℝ)
    (rates : ∀ j, given p (observed aware) (prize j) =
      (![1/2,r,0] : Fin 3 → ℝ) j) :
    given p (prize 1) (observed aware) = r / (1/2+r) ∧
    given p (prize 0) (observed aware) = (1/2) / (1/2+r) := by
  have part (w : Outcome) : ∃! j, prize j w := ⟨w.1,rfl,fun _ e => e.symm⟩
  have pos (j) : 0 < P p (prize j) := by rw [prior]; norm_num
  have ha : 0 < P p (observed aware) := by
    cases aware <;> norm_num [p,P,E,uniform,Fintype.sum_prod_type,Fin.sum_univ_succ,
      Fintype.sum_bool,observed,Fintype.card_prod]
  have h := (bayes p _ prize part pos ha).2
  rw [h 1,h 0]
  simp [rates,prior,Fin.sum_univ_succ]
  constructor <;> rw [← add_mul] <;>
    rw [mul_div_mul_right _ _ (by norm_num : (3:ℝ)⁻¹ ≠ 0)]

/-- x.prob.finite.three-doors.solution, applying Bayes to each host rule. -/
theorem switching :
    given p (prize 1) (observed true) = 2/3 ∧
    given p (prize 0) (observed true) = 1/3 ∧
    given p (prize 1) (observed false) = 1/2 ∧
    given p (prize 0) (observed false) = 1/2 := by
  have a := posterior true 1 (by
    intro j
    fin_cases j <;> norm_num [given,prior,p,P,E,uniform,Fintype.sum_prod_type,
      Fin.sum_univ_succ,Fintype.sum_bool,observed,prize,Fintype.card_prod])
  have b := posterior false (1/2) (by
    intro j
    fin_cases j <;> norm_num [given,prior,p,P,E,uniform,Fintype.sum_prod_type,
      Fin.sum_univ_succ,Fintype.sum_bool,observed,prize,Fintype.card_prod])
  exact ⟨by rw [a.1]; norm_num, by rw [a.2]; norm_num,
    by rw [b.1]; norm_num, by rw [b.2]; norm_num⟩
end Arche.Lessons.FiniteChance.Doors

import Mathlib


namespace Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket2.Average

open Finset
noncomputable section

/-- Each order is represented by the positions occupied by heads. -/
def orders (k : ℕ) := (range 5).powersetCard k
def hits (k r : ℕ) := (orders k).filter (fun s => range r ⊆ s)
def avg (k r : ℕ) : ℝ := ((hits k r).card : ℝ) / (orders k).card

/-- Sum over head counts of the binomial mass times the conditional average. -/
def expectation (p : ℝ) (r : ℕ) :=
  ∑ k ∈ range 6, ((orders k).card : ℝ) * p^k * (1-p)^(5-k) * avg k r

theorem improve_by_averaging :
    (orders 3).card = 10 ∧ (hits 3 1).card = 6 ∧ (hits 3 2).card = 3 ∧ (hits 3 3).card = 1 ∧
    avg 3 1 = 3/5 ∧ avg 3 2 = 3/10 ∧ avg 3 3 = 1/10 ∧
    ∀ p : ℝ, expectation p 1 = p ∧ expectation p 2 = p^2 ∧ expectation p 3 = p^3 := by
  have table : ∀ k : Fin 6, (orders k).card = ![1,5,10,10,5,1] k ∧
      (hits k 1).card = ![0,1,4,6,4,1] k ∧
      (hits k 2).card = ![0,0,1,3,3,1] k ∧
      (hits k 3).card = ![0,0,0,1,2,1] k := by decide
  have a := table 0
  have b := table 1
  have c := table 2
  have d := table 3
  have e := table 4
  have f := table 5
  norm_num at a b c d e f
  simp [expectation, sum_range_succ, avg, a,b,c,d,e,f]
  norm_num
  intro p
  constructor
  · ring
  · constructor <;> ring

end

end Arche.Lessons.Astra.ClaimsDevProbStatisticsRaoBlackwellLargestTicket2.Average

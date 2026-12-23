import Mathlib
import Arche.Lessons.Incidence.Plunnecke
open Finset
open scoped Pointwise Classical
namespace Arche.Lessons.Incidence.Differences
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- x.comb.incidence.differences.solution, first implication. -/
theorem differences (A : Finset G) (ha : A.Nonempty) {K : ℝ}
    (h : ((A+A).card : ℝ) ≤ K*A.card) : ((A-A).card : ℝ) ≤ K^2*A.card := by
  have t := Ruzsa.triangle (-A) A A
  rw [card_neg,Plunnecke.negSize] at t
  apply le_of_mul_le_mul_left _ (by exact_mod_cast ha.card_pos : (0:ℝ)<A.card)
  calc
    _ ≤ ((A+A).card : ℝ)^2 := by rw [sq]; exact_mod_cast t
    _ ≤ (K*A.card)^2 := pow_le_pow_left₀ (by positivity) h _
    _ = _ := by ring

/-- x.comb.incidence.differences.solution, reverse implication. -/
theorem sums (A : Finset G) (ha : A.Nonempty) {K : ℝ}
    (h : ((A-A).card : ℝ) ≤ K*A.card) : ((A+A).card : ℝ) ≤ K^2*A.card := by
  rw [sub_eq_add_neg] at h
  have t := Plunnecke.bound A (-A) ha ha.neg h 2 0
  simpa only [two_nsmul,zero_nsmul,sub_zero,← neg_add,card_neg,Nat.add_zero] using t

/-- x.comb.incidence.differences.solution, both implications. -/
theorem both (A : Finset G) (ha : A.Nonempty) (K : ℝ) :
    (((A+A).card : ℝ) ≤ K*A.card → ((A-A).card : ℝ) ≤ K^2*A.card) ∧
    (((A-A).card : ℝ) ≤ K*A.card → ((A+A).card : ℝ) ≤ K^2*A.card) :=
  ⟨differences A ha,sums A ha⟩
end Arche.Lessons.Incidence.Differences

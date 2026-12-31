import Mathlib

open scoped BigOperators

namespace Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Counts

abbrev Steps := Fin 3 → Bool

def place (start : ℕ) (steps : Steps) (j : Fin 4) : ℕ :=
  start + ∑ i : Fin 3, if i.val < j.val ∧ steps i = true then 1 else 0

def distinctWalks : Finset (Steps × Steps) := Finset.univ.filter fun p =>
  (∀ j : Fin 4, place 0 p.1 j ≠ place 1 p.2 j) ∧
  ((place 0 p.1 3 = 1 ∧ place 1 p.2 3 = 3) ∨
    (place 0 p.1 3 = 3 ∧ place 1 p.2 3 = 1))

theorem two_walkers : distinctWalks.card = 8 := by decide

def positions : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun p => p.1 < p.2

def distanceWeight (p : Fin 4 × Fin 4) : ℕ := (p.2.val - p.1.val)^2

def chance (event : Finset (Fin 4 × Fin 4)) : ℚ :=
  ((∑ p ∈ positions ∩ event, distanceWeight p : ℕ) : ℚ) /
    ((∑ p ∈ positions, distanceWeight p : ℕ) : ℚ)

theorem equal_weights :
    (∑ p ∈ positions, distanceWeight p) = 20 ∧
    chance {(0, 3)} = 9/20 ∧
    chance (Finset.univ.filter fun p => p.1 = 0 ∨ p.2 = 0) = 7/10 := by
  have ht : (∑ p ∈ positions, distanceWeight p) = 20 := by decide
  have h₁ : (∑ p ∈ positions ∩ {(0, 3)}, distanceWeight p) = 9 := by decide
  have h₂ : (∑ p ∈ positions ∩ (Finset.univ.filter fun p => p.1 = 0 ∨ p.2 = 0),
      distanceWeight p) = 14 := by decide
  refine ⟨ht, ?_, ?_⟩
  · norm_num [chance, ht, h₁]
  · norm_num [chance, ht, h₂]

end Arche.Lessons.Astra.ClaimsDevCombLozengesTriangleNoOneArranged2.Counts

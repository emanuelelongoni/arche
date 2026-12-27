import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityLearnedGleeb2.Pictures

inductive Shape | circle | square deriving DecidableEq
inductive Colour | red | blue deriving DecidableEq

open Shape Colour
abbrev Picture := List (Shape × Colour)

def notAll (s : Shape) (c : Colour) (p : Picture) : Prop :=
  ∃ x ∈ p, x.1 = s ∧ x.2 ≠ c

def notOnly (s : Shape) (c : Colour) (p : Picture) : Prop :=
  ∃ x ∈ p, x.2 = c ∧ x.1 ≠ s

def first : Picture := [(circle, red), (circle, blue), (square, red)]
def second : Picture := [(circle, red), (circle, red), (square, red)]
def third : Picture := [(circle, red), (circle, red), (square, blue)]
def fourth : Picture := [(circle, blue), (square, red)]

theorem which_picture :
    (notAll circle red first ∧ notOnly circle red first) ∧
    (¬ notAll circle red second ∧ notOnly circle red second) ∧
    (¬ notAll circle red third ∧ ¬ notOnly circle red third) ∧
    (notAll circle red fourth ∧ notOnly circle red fourth) := by
  simp [notAll, notOnly, first, second, third, fourth]

def Correct (s : Shape) (c : Colour) : Prop :=
  ∀ p : Picture, (s,c) ∈ p ↔ notOnly circle red p

theorem another_rule :
    ¬ Correct circle red ∧ Correct square red ∧ ¬ Correct square blue ∧ ¬ Correct circle blue ∧
    (∀ p : Picture, (circle, blue) ∈ p ↔ notAll circle red p) ∧
    (∃ p : Picture, (square, red) ∈ p ∧ ¬ notOnly square blue p) := by
  refine ⟨fun h => ?_, ?_, fun h => ?_, fun h => ?_, ?_, second, ?_⟩
  · simpa [third, notOnly] using h third
  · intro p
    constructor
    · exact fun h => ⟨(square, red), h, rfl, by decide⟩
    · rintro ⟨⟨s,c⟩, hm, hc, hs⟩
      cases s <;> cases c <;> simp_all
  · simpa [third, notOnly] using h third
  · simpa [second, notOnly] using h second
  · intro p
    constructor
    · exact fun h => ⟨(circle, blue), h, rfl, by decide⟩
    · rintro ⟨⟨s,c⟩, hm, hs, hc⟩
      cases s <;> cases c <;> simp_all
  · simp [second, notOnly]

end Arche.Lessons.Astra.ClaimsDevLingQuantityLearnedGleeb2.Pictures

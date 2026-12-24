import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace Arche.Developments.ProductsComplementHomomorphicSection.Check03

set_option maxHeartbeats 2000000

theorem representatives : ∀ x : Fin 6,
    ((x.val % 2 = 0 ∧ x.val % 3 = 0) ↔ x = 0) ∧
    ((x.val % 2 = 0 ∧ x.val % 3 = 1) ↔ x = 4) ∧
    ((x.val % 2 = 0 ∧ x.val % 3 = 2) ↔ x = 2) ∧
    ((x.val % 3 = 0 ∧ x.val % 2 = 0) ↔ x = 0) ∧
    ((x.val % 3 = 0 ∧ x.val % 2 = 1) ↔ x = 3) := by decide

-- Hence the homomorphic sections with these images are the keyed ones.
theorem certificate :
    (∀ s : Fin 3 → Fin 6,
      ((∀ x, (s x).val % 3 = x.val) ∧ (∀ x y, s (x+y) = s x + s y) ∧
        (∀ g, (∃ x, s x = g) ↔ g.val % 2 = 0)) ↔ (s 0 = 0 ∧ s 1 = 4 ∧ s 2 = 2)) ∧
    (∀ s : Fin 2 → Fin 6,
      ((∀ x, (s x).val % 2 = x.val) ∧ (∀ x y, s (x+y) = s x + s y) ∧
        (∀ g, (∃ x, s x = g) ↔ g.val % 3 = 0)) ↔ (s 0 = 0 ∧ s 1 = 3)) := by
  constructor
  · intro s
    constructor
    · rintro ⟨h, _, im⟩
      exact ⟨((representatives _).1).mp ⟨(im _).mp ⟨0, rfl⟩, h 0⟩,
        ((representatives _).2.1).mp ⟨(im _).mp ⟨1, rfl⟩, h 1⟩,
        ((representatives _).2.2.1).mp ⟨(im _).mp ⟨2, rfl⟩, h 2⟩⟩
    · rintro ⟨a, b, c⟩
      have e : s = ![0,4,2] := by funext x; fin_cases x <;> simpa
      subst e
      decide
  · intro s
    constructor
    · rintro ⟨h, _, im⟩
      exact ⟨((representatives _).2.2.2.1).mp ⟨(im _).mp ⟨0, rfl⟩, h 0⟩,
        ((representatives _).2.2.2.2).mp ⟨(im _).mp ⟨1, rfl⟩, h 1⟩⟩
    · rintro ⟨a, b⟩
      have e : s = ![0,3] := by funext x; fin_cases x <;> simpa
      subst e
      decide

#print axioms certificate

end Arche.Developments.ProductsComplementHomomorphicSection.Check03

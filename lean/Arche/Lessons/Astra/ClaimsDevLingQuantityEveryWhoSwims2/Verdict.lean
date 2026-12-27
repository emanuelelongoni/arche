import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims2.Verdict

/-- The six elements of Fin 6 are labelled 1 through 6. -/
def names (s : Finset ℕ) : Set (Fin 6) := {i | i.val + 1 ∈ s}

def Conservative (Q : Set (Fin 6) → Set (Fin 6) → Prop) : Prop :=
  ∀ A B, Q A B ↔ Q A (A ∩ B)

def exampleQ (A _B : Set (Fin 6)) : Prop := A = names {1,2,3}

theorem same_verdict :
    (∀ Q, Conservative Q → Q (names {1,2,3}) (names {2,3,4}) →
      Q (names {1,2,3}) (names {2,3}) ∧ Q (names {1,2,3}) (names {2,3,5,6})) ∧
    Conservative exampleQ ∧ exampleQ (names {1,2,3}) (names {2,3,4}) ∧
    ¬ exampleQ (names {1,2,3,4}) (names {2,3,4}) ∧
    ¬ exampleQ (names {2,3,4}) (names {1,2,3}) := by
  have h₀ : names {1,2,3} ∩ names {2,3,4} = names {2,3} := by
    ext i; fin_cases i <;> simp [names]
  have h₁ : names {1,2,3} ∩ names {2,3,5,6} = names {2,3} := by
    ext i; fin_cases i <;> simp [names]
  refine ⟨?_, fun _ _ => Iff.rfl, rfl, ?_, ?_⟩
  · intro Q hQ h
    rw [hQ _ (names {2,3,4}),h₀] at h
    exact ⟨h,(hQ _ _).mpr (by rw [h₁]; exact h)⟩
  · intro he
    have ha : (3 : Fin 6) ∈ names {1,2,3,4} := by simp [names]
    rw [show names {1,2,3,4} = names {1,2,3} from he] at ha
    simp [names] at ha
  · intro he
    have ha : (3 : Fin 6) ∈ names {2,3,4} := by simp [names]
    rw [show names {2,3,4} = names {1,2,3} from he] at ha
    simp [names] at ha

end Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims2.Verdict

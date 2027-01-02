import Arche.Lessons.First.W1Sentences.Values
import Mathlib.Algebra.Ring.Int.Parity

set_option autoImplicit false

namespace Arche.Developments.FourCards.Claim7

/-!
Certificate for the denial of "if … then" and for "if … then" without "if" in
`dev.logic.sentences.values.four-cards`, section "Only one way to break a promise", and for the squares
in the section "Turned round, and turned inside out".

Formulas and their values are those of the certificate of `logic.sentences.normal-form`; `A.Equiv B` is
`A ≡ B`, the same value for all values of the variables.
-/

open Arche.Lessons.First.W1Sentences.Values
open Arche.Lessons.First.W1Sentences.Values.PForm

/-- `¬ (A → B) ≡ A ∧ ¬ B` -/
theorem not_imp_equiv (A B : PForm) : (A.imp B).not.Equiv (A.and B.not) := fun v => by
  simp only [PForm.not, value]
  cases A.value v <;> cases B.value v <;> rfl

/-- `A → B ≡ ¬ A ∨ B` -/
theorem imp_equiv (A B : PForm) : (A.imp B).Equiv (A.not.or B) := fun v => by
  simp only [PForm.not, value]
  cases A.value v <;> cases B.value v <;> rfl

/-- `A → B ≡ ¬ B → ¬ A` -/
theorem contrapositive_equiv (A B : PForm) : (A.imp B).Equiv (B.not.imp A.not) := fun v => by
  simp only [PForm.not, value]
  cases A.value v <;> cases B.value v <;> rfl

/-- If `n` is odd, then `n²` is odd: `(2k + 1)² = 2(2k² + 2k) + 1`. -/
theorem odd_sq {R : Type*} [CommSemiring R] {n : R} (h : Odd n) : Odd (n ^ 2) := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨2 * k ^ 2 + 2 * k, by ring⟩

/-- The certificate. -/
theorem certificate :
    -- `A → B` is false exactly if `A` is true and `B` is false
    (∀ (A B : PForm) (v : ℕ → Bool),
      (A.imp B).value v = false ↔ A.value v = true ∧ B.value v = false) ∧
    -- `¬ (A → B) ≡ A ∧ ¬ B` and `A → B ≡ ¬ A ∨ B`, for any two formulas
    (∀ A B : PForm, (A.imp B).not.Equiv (A.and B.not)) ∧
    (∀ A B : PForm, (A.imp B).Equiv (A.not.or B)) ∧
    -- the contrapositive `A → B ≡ ¬ B → ¬ A`
    (∀ A B : PForm, (A.imp B).Equiv (B.not.imp A.not)) ∧
    -- the same for statements
    (∀ p q : Prop, (¬ (p → q) ↔ p ∧ ¬ q) ∧ ((p → q) ↔ ¬ p ∨ q) ∧ ((p → q) ↔ (¬ q → ¬ p))) ∧
    -- said of every `n`: the denial says that there is an `n` with `A` and without `B`
    (∀ (X : Type*) (A B : X → Prop), ¬ (∀ n, A n → B n) ↔ ∃ n, A n ∧ ¬ B n) ∧
    -- if `n²` is even, then `n` is even, for natural numbers and for all whole numbers
    (∀ n : ℕ, Even (n ^ 2) → Even n) ∧ ∀ n : ℤ, Even (n ^ 2) → Even n := by
  refine ⟨fun A B v => ?_, not_imp_equiv, imp_equiv, contrapositive_equiv,
    fun p q => ⟨Classical.not_imp, imp_iff_not_or, not_imp_not.symm⟩,
    fun X A B => by simp only [not_forall, exists_prop], fun n => ?_, fun n => ?_⟩
  · simp only [value]
    cases A.value v <;> cases B.value v <;> decide
  · rw [← not_imp_not, Nat.not_even_iff_odd, Nat.not_even_iff_odd]
    exact odd_sq
  · rw [← not_imp_not, Int.not_even_iff_odd, Int.not_even_iff_odd]
    exact odd_sq

end Arche.Developments.FourCards.Claim7

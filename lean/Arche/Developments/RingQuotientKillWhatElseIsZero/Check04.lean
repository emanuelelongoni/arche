import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

namespace Arche.Developments.RingQuotientKillWhatElseIsZero.Check04

universe u

def AbsorbsLeft {R : Type*} [Ring R] (I : AddSubgroup R) : Prop :=
  ∀ r : R, ∀ i ∈ I, r * i ∈ I

def AbsorbsRight {R : Type*} [Ring R] (I : AddSubgroup R) : Prop :=
  ∀ r : R, ∀ i ∈ I, i * r ∈ I

abbrev M := Matrix (Fin 2) (Fin 2) ℤ

/-- Matrices whose first column is zero: a left ideal. -/
def firstColumnZero : AddSubgroup M where
  carrier := {A | A 0 0 = 0 ∧ A 1 0 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨h1, h2⟩ ⟨k1, k2⟩
    simp [h1, h2, k1, k2]
  neg_mem' := by
    rintro A ⟨h1, h2⟩
    simp [h1, h2]

/-- Matrices whose first row is zero: a right ideal. -/
def firstRowZero : AddSubgroup M where
  carrier := {A | A 0 0 = 0 ∧ A 0 1 = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨h1, h2⟩ ⟨k1, k2⟩
    simp [h1, h2, k1, k2]
  neg_mem' := by
    rintro A ⟨h1, h2⟩
    simp [h1, h2]

theorem firstColumnZero_left : AbsorbsLeft firstColumnZero := by
  rintro r i ⟨h1, h2⟩
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2]

theorem firstRowZero_right : AbsorbsRight firstRowZero := by
  rintro r i ⟨h1, h2⟩
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2]

/-- Blank 1 is "the right", blank 2 is "the left", blank 3 is "the second factor only". -/
theorem certificate :
    -- Blank 1: absorbing on the right suffices for `(a - b)c`; absorbing on the left does not.
    ((∀ (R : Type u) [Ring R] (I : AddSubgroup R), AbsorbsRight I →
        ∀ a b c : R, a - b ∈ I → (a - b) * c ∈ I) ∧
      (∃ (R : Type) (_ : Ring R) (I : AddSubgroup R), AbsorbsLeft I ∧
        ∃ a b c : R, a - b ∈ I ∧ (a - b) * c ∉ I)) ∧
    -- Blank 2: absorbing on the left suffices for `b(c - d)`; absorbing on the right does not.
    ((∀ (R : Type u) [Ring R] (I : AddSubgroup R), AbsorbsLeft I →
        ∀ b c d : R, c - d ∈ I → b * (c - d) ∈ I) ∧
      (∃ (R : Type) (_ : Ring R) (I : AddSubgroup R), AbsorbsRight I ∧
        ∃ b c d : R, c - d ∈ I ∧ b * (c - d) ∉ I)) ∧
    -- Blank 3: for a left ideal the second factor may be renamed, the first may not.
    ((∀ (R : Type u) [Ring R] (I : AddSubgroup R), AbsorbsLeft I →
        ∀ a c d : R, c - d ∈ I → a * c - a * d ∈ I) ∧
      (∃ (R : Type) (_ : Ring R) (I : AddSubgroup R), AbsorbsLeft I ∧
        ∃ a b c : R, a - b ∈ I ∧ a * c - b * c ∉ I)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro R _ I h a b c hab
    exact h c _ hab
  · refine ⟨M, inferInstance, firstColumnZero, firstColumnZero_left,
      !![0, 1; 0, 0], 0, !![0, 0; 1, 0], ?_, ?_⟩
    · simp [firstColumnZero]
    · simp [firstColumnZero]
  · intro R _ I h b c d hcd
    exact h b _ hcd
  · refine ⟨M, inferInstance, firstRowZero, firstRowZero_right,
      !![0, 1; 0, 0], !![0, 0; 1, 0], 0, ?_, ?_⟩
    · simp [firstRowZero]
    · simp [firstRowZero]
  · intro R _ I h a c d hcd
    rw [← mul_sub]
    exact h a _ hcd
  · refine ⟨M, inferInstance, firstColumnZero, firstColumnZero_left,
      !![0, 1; 0, 0], 0, !![0, 0; 1, 0], ?_, ?_⟩
    · simp [firstColumnZero]
    · simp [firstColumnZero]

#print axioms certificate
end Arche.Developments.RingQuotientKillWhatElseIsZero.Check04

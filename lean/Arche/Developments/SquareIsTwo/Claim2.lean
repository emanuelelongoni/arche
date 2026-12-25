import Arche.Developments.SquareIsTwo.Claim1

set_option autoImplicit false

namespace Arche.Developments.SquareIsTwo.Claim2

open Arche.Lessons.First.W1Sentences Syntax Claim1

/-!
Certificate for the claim `m2` of `dev.logic.sentences.truth.square-is-two`, stated in the sections
"Marks on paper" and "Has this said anything at all?".

The proof by induction on the formula is the one of the certificate of `logic.sentences.free-variables`,
`Semantics.free_variables`. Variables have names there, and a quantifier overwrites. The variables `x`
and `y` of the example are the variables number `0` and `1`.
-/

universe u v w

/-- The formula `x = y ∧ ∃ y, y · y = x`. -/
def example₁ : Formula calcLang :=
  .and (.eq (.var 0) (.var 1)) (.ex 1 (.eq (mul (.var 1) (.var 1)) (.var 0)))

/-- The claim `m2`. -/
theorem certificate :
    -- for every language, structure and formula, only the free variables count
    (∀ (L : Language.{u, v}) (M : Type w) (S : Str L M) (φ : Formula L) (a b : ℕ → M),
      (∀ x ∈ φ.free, a x = b x) → (φ.Holds S a ↔ φ.Holds S b)) ∧
    -- the truth of a sentence does not depend on the assignment
    (∀ (L : Language.{u, v}) (M : Type w) (S : Str L M) (φ : Formula L), φ.free = ∅ →
      (∀ a b : ℕ → M, φ.Holds S a ↔ φ.Holds S b) ∧
      ((∀ a, φ.Holds S a) ∨ ∀ a, ¬ φ.Holds S a)) ∧
    -- in `x = y ∧ ∃ y, y · y = x` exactly `x` and `y` are free
    example₁.free = {0, 1} ∧
    -- in its part `∃ y, y · y = x` only `x` is free
    (Formula.ex 1 (.eq (mul (.var 1) (.var 1)) (.var 0)) : Formula calcLang).free = {0} := by
  have key : ∀ (L : Language.{u, v}) (M : Type w) (S : Str L M) (φ : Formula L), φ.free = ∅ →
      ∀ a b : ℕ → M, φ.Holds S a ↔ φ.Holds S b := fun L M S φ h a b =>
    Semantics.free_variables S φ fun x hx => by simp [h] at hx
  have h2 : (Formula.ex 1 (.eq (mul (.var 1) (.var 1)) (.var 0)) : Formula calcLang).free = {0} := by
    ext x
    simp only [mul, Formula.free, Term.vars, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega
  refine ⟨fun L M S φ a b h => Semantics.free_variables S φ h,
    fun L M S φ h => ⟨key L M S φ h, ?_⟩, ?_, h2⟩
  · by_cases H : ∃ a, φ.Holds S a
    · obtain ⟨a, ha⟩ := H
      exact Or.inl fun b => (key L M S φ h a b).1 ha
    · exact Or.inr fun a ha => H ⟨a, ha⟩
  · rw [example₁, Formula.free, h2]
    ext x
    simp only [Formula.free, Term.vars, Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    omega

end Arche.Developments.SquareIsTwo.Claim2

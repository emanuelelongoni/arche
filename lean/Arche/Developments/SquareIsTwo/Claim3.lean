import Arche.Lessons.First.W1Sentences.Quantifiers
import Arche.Lessons.First.W1Sentences.Semantics

set_option autoImplicit false

namespace Arche.Developments.SquareIsTwo.Claim3

open Arche.Lessons.First.W1Sentences Syntax Quantifiers Function

/-!
Certificate for the claim `m3` of `dev.logic.sentences.truth.square-is-two`, stated in the section
"What may be put in place of a letter?".

The variables `x` and `y` are the variables number `0` and `1`. From the certificate of
`logic.sentences.false-substitution`: `noSymbols` is the language without symbols, `two` its structure
with the two elements `0` and `1`, and `other 1 0` the formula `∃ y, ¬ y = x`. The theorem on
substitution is the one of the certificate of `logic.sentences.substitution`.
-/

universe u v w

/-- The sum `(n + 1) + (n + 2) + (n + 3)`, written with a bound letter `k`. -/
def S {R : Type u} [CommRing R] (n : R) : R := ∑ k ∈ Finset.Icc (1 : ℕ) 3, (n + k)

theorem icc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide

theorem S_eq {R : Type u} [CommRing R] (n : R) : S n = (n + 1) + (n + 2) + (n + 3) := by
  simp [S, icc, add_assoc]

/-- The claim `m3`. -/
theorem certificate :
    -- the claim "what holds for all holds for each" is false
    (¬ ∀ (L : Language.{0, 0}) (M : Type) (_ : Nonempty M) (S : Str L M) (φ : Formula L) (x : ℕ),
      (∀ a, (Formula.all x φ).Holds S a) → ∀ (t : Term L) (a : ℕ → M), (φ.subst x t).Holds S a) ∧
    -- for `φ = ∃ y, ¬ y = x` and `M = {0, 1}`: `∀ x φ` is true, `φ[y/x]` is `∃ y, ¬ y = y`, and it
    -- is false
    (other 1 0 = .ex 1 (Formula.eq (.var 1) (.var 0)).not ∧
      (∀ a, (Formula.all 0 (other 1 0)).Holds two a) ∧
      (other 1 0).subst 0 (.var 1) = .ex 1 (Formula.eq (.var 1) (.var 1)).not ∧
      ∀ a, ¬ ((other 1 0).subst 0 (.var 1)).Holds two a) ∧
    -- the condition of the theorem is violated there
    ¬ (other 1 0).FreeFor 0 (.var 1) ∧
    -- the theorem on substitution, for every language, structure and assignment
    (∀ (L : Language.{u, v}) (φ : Formula L) (x : ℕ) (t : Term L), φ.FreeFor x t →
      ∀ (M : Type w) (S : Str L M) (a : ℕ → M),
        (φ.subst x t).Holds S a ↔ φ.Holds S (update a x (t.value S a))) ∧
    -- the sums, for numbers from any commutative ring
    (∀ (R : Type u) [CommRing R],
      (∀ n : R, S n = (n + 1) + (n + 2) + (n + 3) ∧ S n = 3 * n + 6) ∧
      ∑ k ∈ Finset.Icc (1 : ℕ) 3, ((k : R) + k) = 12 ∧
      ∀ k : R, S k = ∑ j ∈ Finset.Icc (1 : ℕ) 3, (k + j)) ∧
    -- so catching the letter gives a wrong value, except by chance for `k = 2`
    ∀ k : ℤ, S k = ∑ k ∈ Finset.Icc (1 : ℕ) 3, ((k : ℤ) + k) ↔ k = 2 := by
  obtain ⟨h1, ⟨h2, h3, h4⟩, h5, -⟩ := false_substitution
  refine ⟨h1, ⟨rfl, h2, h3, h4⟩, h5, fun L φ x t h M S a => Semantics.substitution S φ x t h a,
    fun R _ => ⟨fun n => ⟨S_eq n, by rw [S_eq]; ring⟩, ?_, fun k => rfl⟩, fun k => ?_⟩
  · simp only [icc]
    norm_num
  · rw [S_eq]
    simp only [icc]
    norm_num
    omega

end Arche.Developments.SquareIsTwo.Claim3

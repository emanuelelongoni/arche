import Arche.Lessons.Next.N8Truth.Completeness

/-!
# What never clashes in finite number does not clash

Certificate for `logic.compact.countable.proof`: compactness for countable languages, by way of
derivations.
-/

namespace Arche.Lessons.Next.N8Compact.Countable

open Arche.Lessons.First.W1Sentences Syntax
open Arche.Lessons.Next.N8Truth Lists ModelExists Completeness

universe u v w

variable {L : Language.{u, v}}

/-- `T` has a model on a type of the universe `w`. Structures have at least one element. -/
def HasModel (T : Set (Formula L)) : Prop :=
  ∃ (M : Type w) (_ : Nonempty M) (S : Str L M), IsModel S T

/-- A derivation from `T` uses only finitely many sentences of `T`, and it is a derivation from this
finite part. -/
theorem finite_part {T : Set (Formula L)} {φ : Formula L} (h : Derives T φ) :
    ∃ T₀ : Set (Formula L), T₀ ⊆ T ∧ T₀.Finite ∧ Derives T₀ φ := by
  obtain ⟨Γ, h1, h2⟩ := h
  exact ⟨Γ, h1, Γ.finite_toSet, Γ, subset_rfl, h2⟩

/-- **Step 1**, first half. If every finite part of `T` has a model, then `T` is consistent. -/
theorem consistent_of_finite {T : Set (Formula L)}
    (h : ∀ T₀ ⊆ T, T₀.Finite → HasModel.{u, v, w} T₀) : Consistent T := by
  intro hd
  obtain ⟨T₀, h1, h2, h3⟩ := finite_part hd
  -- `T₀` has a model, `⊥` would be true in it by soundness, and `⊥` is never true
  obtain ⟨M, hM, S, hS⟩ := h T₀ h1 h2
  exact true_of_derives h3 hS fun _ => Classical.arbitrary M

/-- Certifies `logic.compact.countable.proof`. Let `T` be a set of sentences of a countable language.
(a) If every finite subset of `T` has a model (of any size), then `T` has a finite or countable model.
(b) If a sentence `φ` is true in every model of `T`, then there is a finite subset of `T` such that `φ`
is true in every model of it (of any size). -/
theorem compactness (hL : CountableLanguage L) (T : Set (Formula L)) (hT : Sentences T) :
    ((∀ T₀ ⊆ T, T₀.Finite → HasModel.{u, v, w} T₀) →
      ∃ (M : Type u) (_ : Nonempty M) (_ : Countable M) (S : Str L M), IsModel S T) ∧
    ∀ φ : Formula L, IsSentence φ →
      (∀ (M : Type u) [Nonempty M] (S : Str L M), IsModel S T → True' S φ) →
      ∃ T₀ ⊆ T, T₀.Finite ∧
        ∀ (M : Type w) [Nonempty M] (S : Str L M), IsModel S T₀ → True' S φ := by
  constructor
  · -- Step 1
    intro h
    exact model_existence L hL T hT (consistent_of_finite h)
  · -- Step 2: `φ` can be derived from `T`, so from a finite part, and soundness applies to this part
    intro φ hφ h
    have hd : Derives T φ := (completeness.{u, v, u} hL T hT φ hφ).1.2 h
    obtain ⟨T₀, h1, h2, h3⟩ := finite_part hd
    exact ⟨T₀, h1, h2, fun M _ S hS => true_of_derives h3 hS⟩

end Arche.Lessons.Next.N8Compact.Countable

import Arche.Lessons.First.W1Sentences.Rules

/-!
# Lists of sentences without a contradiction

The definitions of `logic.truth.consistent`, shared by the certificates of this folder. The calculus is
the one of `logic.sentences.rules`, formalised in `W1Sentences.Rules`.
-/

namespace Arche.Lessons.Next.N8Truth.Lists

open Arche.Lessons.First.W1Sentences Syntax Rules
open scoped Classical

universe u v w

variable {L : Language.{u, v}}

/-- A sentence has no free variables. -/
def IsSentence (φ : Formula L) : Prop := φ.free = ∅

/-- A set of sentences. -/
def Sentences (T : Set (Formula L)) : Prop := ∀ φ ∈ T, IsSentence φ

/-- `T ⊢ φ`: `φ` is derivable from finitely many members of `T`. -/
def Derives (T : Set (Formula L)) (φ : Formula L) : Prop :=
  ∃ Γ : Finset (Formula L), (Γ : Set (Formula L)) ⊆ T ∧ Derivable Γ φ

/-- `T` is consistent: `⊥` is not derivable from it. -/
def Consistent (T : Set (Formula L)) : Prop := ¬ Derives T .bot

/-- A sentence is true in a structure: for one assignment, and then for all. -/
def True' {M : Type w} (S : Str L M) (φ : Formula L) : Prop := ∀ a : ℕ → M, φ.Holds S a

/-- All members of `T` are true in `S`. Nonemptiness of `M` is asked for where it is used. -/
def IsModel {M : Type w} (S : Str L M) (T : Set (Formula L)) : Prop := ∀ φ ∈ T, True' S φ

/-- A language is countable if its symbols can be put in a list. -/
def CountableLanguage (L : Language.{u, v}) : Prop :=
  (∀ k, Countable (L.Fn k)) ∧ ∀ k, Countable (L.Rel k)

/-- The statement of `logic.truth.model-existence`: a consistent set of sentences of a countable
language has a finite or countable model. -/
def ModelExistence : Prop :=
  ∀ (L : Language.{u, v}), CountableLanguage L → ∀ T : Set (Formula L), Sentences T → Consistent T →
    ∃ (M : Type u) (_ : Nonempty M) (_ : Countable M) (S : Str L M), IsModel S T

end Arche.Lessons.Next.N8Truth.Lists

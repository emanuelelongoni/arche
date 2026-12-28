import Arche.Lessons.First.W1Sentences.Symmetry
import Arche.Lessons.Next.N8Truth.ModelExists

/-!
# One countable model, one answer to every question

Certificate for `logic.truth.one-countable.proof`. The lemmas on derivations from a set of sentences are
taken from `Renaming.lean`, and the existence of models from `ModelExists.lean`.
-/

namespace Arche.Lessons.Next.N8Truth.OneCountable

open Arche.Lessons.First.W1Sentences Syntax Rules Symmetry Lists
open Renaming (isSentence_not derives_of_not split weaken)
open ModelExists (true_of_derives)
open scoped Classical

universe u v w w'

variable {L : Language.{u, v}} {T : Set (Formula L)} {φ : Formula L}

/-! ### Sentences in a structure -/

/-- A sentence is true as soon as it is true for one assignment. -/
theorem true_of_holds {M : Type w} {S : Str L M} (hφ : IsSentence φ) {a : ℕ → M}
    (h : φ.Holds S a) : True' S φ := fun b =>
  (Semantics.free_variables S φ fun x hx => by rw [show φ.free = ∅ from hφ] at hx; exact hx.elim).1 h

/-- `¬φ` is true exactly if `φ` is not true. -/
theorem true_not {M : Type w} [Nonempty M] {S : Str L M} (hφ : IsSentence φ) :
    True' S φ.not ↔ ¬ True' S φ :=
  ⟨fun h k => h (fun _ => Classical.arbitrary M) (k _), fun h _ k => h (true_of_holds hφ k)⟩

/-- Isomorphic structures have the same true sentences: the theorem `logic.sentences.isomorphism`. -/
theorem true_iso {M : Type w} {N : Type w'} [Nonempty M] {S : Str L M} {S' : Str L N} {h : M → N}
    (hh : IsIso S S' h) (hφ : IsSentence φ) : True' S φ ↔ True' S' φ :=
  (isomorphism hh φ).2 hφ

theorem isModel_insert {M : Type w} {S : Str L M} :
    IsModel S (insert φ T) ↔ True' S φ ∧ IsModel S T := Set.forall_mem_insert ..

/-! ### Derivations from a set of sentences -/

/-- If `T ∪ {φ}` is contradictory, then `T ⊢ ¬φ`. -/
theorem derives_not_of (hφ : IsSentence φ) (h : ¬ Consistent (insert φ T)) : Derives T φ.not := by
  obtain ⟨Γ, hΓ, h⟩ := split hφ (not_not.1 h)
  exact ⟨Γ, hΓ, .imp_intro h⟩

/-! ### The theorem -/

/-- Step 1: `φ` and `¬φ` together would give `⊥`. -/
theorem not_both (hT : Sentences T) (hc : Consistent T) :
    ¬ (Derives T φ ∧ Derives T φ.not) := by
  rintro ⟨⟨Γ, hΓ, h⟩, ⟨Δ, hΔ, k⟩⟩
  have h1 : Derivable (Γ ∪ Δ) φ := weaken h Δ fun δ hδ => hT δ (hΔ hδ)
  have h2 : Derivable (Γ ∪ Δ) φ.not :=
    Finset.union_comm Δ Γ ▸ weaken k Γ fun δ hδ => hT δ (hΓ hδ)
  refine hc ⟨Γ ∪ Δ, ?_, .imp_elim h2 h1⟩
  rw [Finset.coe_union]
  exact Set.union_subset hΓ hΔ

/-- The theorem on the existence of models, for `T` with one more sentence. -/
theorem exists_model (hL : CountableLanguage L) (hT : Sentences T)
    (hφ : IsSentence φ) (hc : Consistent (insert φ T)) :
    ∃ (M : Type u) (_ : Nonempty M) (_ : Countable M) (S : Str L M), True' S φ ∧ IsModel S T := by
  obtain ⟨M, h1, h2, S, hS⟩ :=
    ModelExists.model_existence L hL (insert φ T) (Set.forall_mem_insert.2 ⟨hφ, hT⟩) hc
  exact ⟨M, h1, h2, S, isModel_insert.1 hS⟩

/-- Step 2: at least one of `φ` and `¬φ` can be derived. -/
theorem one_of_both (hL : CountableLanguage L) (hT : Sentences T)
    (hinf : ∀ (M : Type u) [Nonempty M] [Finite M] (S : Str L M), ¬ IsModel S T)
    (hiso : ∀ (M N : Type u) [Countable M] [Infinite M] [Countable N] [Infinite N]
      (S : Str L M) (S' : Str L N), IsModel S T → IsModel S' T → ∃ h : M → N, IsIso S S' h)
    (hφ : IsSentence φ) : Derives T φ ∨ Derives T φ.not := by
  by_contra H
  obtain ⟨H1, H2⟩ := not_or.1 H
  -- both extensions are consistent
  have c1 : Consistent (insert φ.not T) := by_contra fun h => H1 (derives_of_not hφ (not_not.1 h))
  have c2 : Consistent (insert φ T) := by_contra fun h => H2 (derives_not_of hφ h)
  -- so they have finite or countable models
  obtain ⟨M, _, _, S, hS, hST⟩ := exists_model hL hT (isSentence_not hφ) c1
  obtain ⟨N, _, _, S', hS', hST'⟩ := exists_model hL hT hφ c2
  -- which are infinite, and hence isomorphic
  have : Infinite M := not_finite_iff_infinite.1 fun _ => hinf M S hST
  have : Infinite N := not_finite_iff_infinite.1 fun _ => hinf N S' hST'
  obtain ⟨h, hh⟩ := hiso M N S S' hST hST'
  exact (true_not hφ).1 hS ((true_iso hh hφ).2 hS')

/-- Certifies `logic.truth.one-countable.proof`. Let `T` be a consistent set of sentences of a countable
language without a finite model, and let any two countably infinite models be isomorphic. Then exactly
one of `T ⊢ φ` and `T ⊢ ¬φ` holds for each sentence `φ`, and any two models, of any size, have the same
true sentences. -/
theorem one_countable (hL : CountableLanguage L) (hT : Sentences T)
    (hc : Consistent T)
    (hinf : ∀ (M : Type u) [Nonempty M] [Finite M] (S : Str L M), ¬ IsModel S T)
    (hiso : ∀ (M N : Type u) [Countable M] [Infinite M] [Countable N] [Infinite N]
      (S : Str L M) (S' : Str L N), IsModel S T → IsModel S' T → ∃ h : M → N, IsIso S S' h) :
    (∀ φ : Formula L, IsSentence φ →
      (Derives T φ ∨ Derives T φ.not) ∧ ¬ (Derives T φ ∧ Derives T φ.not)) ∧
    ∀ (M : Type w) (N : Type w') [Nonempty M] [Nonempty N] (S : Str L M) (S' : Str L N),
      IsModel S T → IsModel S' T → ∀ φ : Formula L, IsSentence φ → (True' S φ ↔ True' S' φ) := by
  refine ⟨fun φ hφ => ⟨one_of_both hL hT hinf hiso hφ, not_both hT hc⟩, ?_⟩
  -- Step 3
  intro M N _ _ S S' hS hS' φ hφ
  rcases one_of_both hL hT hinf hiso hφ with h | h
  · exact iff_of_true (true_of_derives h hS) (true_of_derives h hS')
  · exact iff_of_false ((true_not hφ).1 (true_of_derives h hS)) ((true_not hφ).1 (true_of_derives h hS'))

end Arche.Lessons.Next.N8Truth.OneCountable

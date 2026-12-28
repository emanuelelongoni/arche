import Arche.Lessons.Next.N8Truth.ModelExists

/-!
# What is true in every model can be derived

Certificate for `logic.truth.completeness.proof`.
-/

namespace Arche.Lessons.Next.N8Truth.Completeness

open Arche.Lessons.First.W1Sentences Syntax Lists Renaming ModelExists

universe u v w

variable {L : Language.{u, v}}

/-- **Step 2.** If `T ⊢ φ` fails, then `φ` is false in some model of `T`, which can be taken finite or
countable. -/
theorem exists_countermodel (hL : CountableLanguage L) {T : Set (Formula L)} (hT : Sentences T)
    {φ : Formula L} (hφ : IsSentence φ) (h : ¬ Derives T φ) :
    ∃ (M : Type u) (_ : Nonempty M) (_ : Countable M) (S : Str L M),
      IsModel S T ∧ ∀ a, ¬ φ.Holds S a := by
  -- `T ∪ {¬ φ}` is consistent, by the rule of contradiction
  have hc : Consistent (insert φ.not T) := fun k => h (derives_of_not hφ k)
  obtain ⟨M, hM, hM', S, hS⟩ :=
    model_existence L hL _ (sentences_insert hT (isSentence_not hφ)) hc
  exact ⟨M, hM, hM', S, fun γ hγ => hS γ (Set.mem_insert_of_mem _ hγ),
    fun a => hS φ.not (Set.mem_insert _ _) a⟩

/-- Certifies `logic.truth.completeness.proof`. For a set `T` of sentences and a sentence `φ` of a
countable language, `T ⊢ φ` if and only if `φ` is true in every model of `T`; so a sentence that cannot be
derived is false in some model. The last line is soundness for models in any universe. -/
theorem completeness (hL : CountableLanguage L) (T : Set (Formula L)) (hT : Sentences T)
    (φ : Formula L) (hφ : IsSentence φ) :
    (Derives T φ ↔ ∀ (M : Type u) [Nonempty M] (S : Str L M), IsModel S T → True' S φ) ∧
    (¬ Derives T φ → ∃ (M : Type u) (_ : Nonempty M) (S : Str L M),
      IsModel S T ∧ ∀ a, ¬ φ.Holds S a) ∧
    (Derives T φ → ∀ (M : Type w) [Nonempty M] (S : Str L M), IsModel S T → True' S φ) := by
  have step2 : ¬ Derives T φ → ∃ (M : Type u) (_ : Nonempty M) (S : Str L M),
      IsModel S T ∧ ∀ a, ¬ φ.Holds S a := fun h =>
    let ⟨M, hM, _, S, h1, h2⟩ := exists_countermodel hL hT hφ h
    ⟨M, hM, S, h1, h2⟩
  refine ⟨⟨fun h M _ S hS => true_of_derives h hS, fun h => ?_⟩, step2,
    fun h M _ S hS => true_of_derives h hS⟩
  by_contra hn
  obtain ⟨M, hM, S, h1, h2⟩ := step2 hn
  exact h2 (fun _ => Classical.arbitrary M) (h M S h1 _)

end Arche.Lessons.Next.N8Truth.Completeness

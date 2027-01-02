import Arche.Lessons.Next.N8Truth.WorldOfNames

/-!
# What does not contradict itself exists

Certificate for `logic.truth.model-existence.proof`. `model_existence` is the proposition
`Lists.ModelExistence`, in the form in which other files use it.
-/

namespace Arche.Lessons.Next.N8Truth.ModelExists

open Arche.Lessons.First.W1Sentences Syntax Semantics Rules Lists Renaming Enlarged Witnesses
  WorldOfNames

universe u v w

variable {L : Language.{u, v}}

/-- What is derivable from `T` is true in every model of `T`: soundness, for sets of sentences. -/
theorem true_of_derives {T : Set (Formula L)} {φ : Formula L} (h : Derives T φ) {M : Type w}
    [Nonempty M] {S : Str L M} (hS : IsModel S T) : True' S φ := by
  obtain ⟨Γ, h1, h2⟩ := h
  exact fun a => correct_of_derivable h2 M S a fun γ hγ => hS γ (h1 hγ) a

/-- **Step 1.** If `T` has a model, it is consistent. -/
theorem consistent_of_model {T : Set (Formula L)} {M : Type w} [Nonempty M] {S : Str L M}
    (hS : IsModel S T) : Consistent T :=
  fun h => true_of_derives h hS fun _ => Classical.arbitrary M

/-- The classes of closed terms of a countable language can be put in a list. -/
theorem countable_world (hL : CountableLanguage L) {T : Set (Formula L)} (hT : Sentences T) :
    Countable (World hT) := by
  have := countable_term hL
  have h : Function.Surjective (cls hT) := cls_surjective hT
  exact h.countable

/-- **Step 2.** A consistent set of sentences of a countable language has a finite or countable
model. This is `Lists.ModelExistence`. -/
theorem model_existence : ModelExistence.{u, v} := by
  intro L hL T hT hc
  -- `T*` in the larger language, and the structure of its names
  obtain ⟨T', h1, h2, h3, ha, hb⟩ := witnesses hL T hT hc
  obtain ⟨-, hne, ⟨S, hS, -⟩, hw⟩ := world_of_names h2 h3 ha hb
  refine ⟨World h2, hne, countable_world (countable_larger hL) h2, forget S, fun φ hφ a => ?_⟩
  -- a sentence of `T` is derivable from `T*`, so it is true, and it contains no new constants
  have hm : lift φ ∈ T' := h1 ⟨φ, hφ, rfl⟩
  exact (holds_forget S φ a).1 (((hw S hS).2 _ (h2 _ hm)).2 (derives_mem hm) a)

/-- Certifies `logic.truth.model-existence.proof`. A set `T` of sentences of a countable language has a
model if and only if it is consistent, and in this case it has a finite or countable model. The first
line speaks of models on types of the universe of the symbols, the last one of models of any size. -/
theorem model_exists (hL : CountableLanguage L) (T : Set (Formula L)) (hT : Sentences T) :
    ((∃ (M : Type u) (_ : Nonempty M) (S : Str L M), IsModel S T) ↔ Consistent T) ∧
    (Consistent T → ∃ (M : Type u) (_ : Nonempty M) (_ : Countable M) (S : Str L M), IsModel S T) ∧
    ∀ (M : Type w) [Nonempty M] (S : Str L M), IsModel S T → Consistent T := by
  refine ⟨⟨fun ⟨M, _, S, hS⟩ => consistent_of_model hS, fun hc => ?_⟩, model_existence L hL T hT,
    fun M _ S hS => consistent_of_model hS⟩
  obtain ⟨M, hM, -, S, hS⟩ := model_existence L hL T hT hc
  exact ⟨M, hM, S, hS⟩

end Arche.Lessons.Next.N8Truth.ModelExists

import Arche.Lessons.GroupProofs.FreeWords2.Shared
import Arche.Lessons.GroupProofs.FreeWords2.ReductionOrder

/-! Uniqueness of the reduced form: two deletions can always be rejoined. -/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreeWords2.Diamond

open FreeGroup FreeWords1.Shared Shared

variable {X : Type*}

/-- Two removal steps from one word lead to the same word, or to two words with a common result of
one further step each. -/
theorem rejoin {w w₁ w₂ : List (X × Bool)} (h₁ : Red.Step w w₁) (h₂ : Red.Step w w₂) :
    w₁ = w₂ ∨ ∃ w₁₂, Red.Step w₁ w₁₂ ∧ Red.Step w₂ w₁₂ := by
  obtain ⟨p, y, q, rfl, rfl⟩ := step_iff.mp h₁
  rcases step_cases h₂ with ⟨p', s, rfl⟩ | ⟨q', s, rfl⟩ | rfl
  · exact .inr ⟨p' ++ q, s.append_right, step_mk p' y q⟩
  · exact .inr ⟨p ++ q', s.append_left, step_mk p y q'⟩
  · exact .inl rfl

/-- At most one reduced word lies below `w`, by strong induction on the length of `w`. -/
theorem at_most_one (w : List (X × Bool)) (μ₁ μ₂ : List (X × Bool)) (h₁ : Red w μ₁)
    (h₂ : Red w μ₂) (r₁ : IsReduced μ₁) (r₂ : IsReduced μ₂) : μ₁ = μ₂ := by
  by_cases hw : IsReduced w
  · rw [hw.red_iff_eq.mp h₁, hw.red_iff_eq.mp h₂]
  rcases Relation.ReflTransGen.cases_head h₁ with rfl | ⟨w₁, s₁, k₁⟩
  · exact absurd r₁ hw
  rcases Relation.ReflTransGen.cases_head h₂ with rfl | ⟨w₂, s₂, k₂⟩
  · exact absurd r₂ hw
  have l₁ := s₁.length
  have l₂ := s₂.length
  rcases rejoin s₁ s₂ with rfl | ⟨w₁₂, t₁, t₂⟩
  · exact at_most_one w₁ μ₁ μ₂ k₁ k₂ r₁ r₂
  · obtain ⟨t, ht, rt⟩ := ReductionOrder.exists_reduced w₁₂
    have e₁ := at_most_one w₁ t μ₁ ((Red.Step.to_red t₁).trans ht) k₁ rt r₁
    have e₂ := at_most_one w₂ t μ₂ ((Red.Step.to_red t₂).trans ht) k₂ rt r₂
    exact e₁.symm.trans e₂
termination_by w.length

/-- `grp.free.reduced-words.proof-diamond-lemma`: every word reduces to exactly one reduced word, so
the order in which inverse pairs are deleted does not affect the result. -/
theorem unique_by_diamond : UniqueReducedForm X :=
  .of_atMostOne ReductionOrder.exists_reduced at_most_one

end Arche.Lessons.GroupProofs.FreeWords2.Diamond

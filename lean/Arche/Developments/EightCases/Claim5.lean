import Arche.Lessons.First.W2Structures.Subdirect

set_option autoImplicit false

namespace Arche.Developments.EightCases.Claim5
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.OneClass Arche.Lessons.First.W2Structures.Isomorphisms
open Arche.Lessons.First.W2Structures.Subdirect
universe s v

/-!
Certificate for the claim `m5` of `dev.alg.structures.distributive.eight-cases`, stated in the section
"There are always enough windows".

`α ≤ β` means that the congruence `α` is contained in `β`, `α.quotient` is `A/α`, `α.proj a` is the
class `[a]`, and `eqCong` is equality as a congruence.
-/

/-- All congruences on `A/α` other than equality relate `[a]` to `[b]`: they come from the
congruences on `A` that contain `α`, and all of these except `α` relate `a` to `b`. -/
lemma pair {σ : Signature.{s}} {A : Alg.{s, v} σ} {a b : A} {α : Cong A}
    (h : ∀ β : Cong A, α ≤ β → β ≠ α → β.rel a b) (γ : Cong α.quotient)
    (hγ : γ ≠ eqCong α.quotient) : γ.rel (α.proj a) (α.proj b) := by
  refine (pull_rel γ a b).mp (h (pull γ) (le_pull γ) fun e => hγ ?_)
  refine (eq_eqCong_iff γ).mpr fun p q r => ?_
  obtain ⟨c, rfl⟩ := α.proj_surjective p
  obtain ⟨d, rfl⟩ := α.proj_surjective q
  have r' : (pull γ).rel c d := (pull_rel γ c d).mpr r
  rw [e] at r'
  exact (α.proj_eq c d).mpr r'

/-- The claim `m5`, for every algebra of every signature and any two of its elements. -/
theorem certificate (σ : Signature.{s}) (A : Alg.{s, v} σ) (a b : A) :
    -- the union of a nonempty chain of congruences none of which relates `a` to `b` is a congruence
    -- that does not relate `a` to `b`
    (∀ C : Set (Cong A), C.Nonempty → (∀ α ∈ C, ∀ β ∈ C, α ≤ β ∨ β ≤ α) →
      (∀ α ∈ C, ¬ α.rel a b) →
      ∃ β : Cong A, (∀ x y, β.rel x y ↔ ∃ α ∈ C, α.rel x y) ∧ ¬ β.rel a b) ∧
    -- let `α` not relate `a` to `b`, while every strictly larger congruence does
    (∀ α : Cong A, ¬ α.rel a b → (∀ β : Cong A, α ≤ β → β ≠ α → β.rel a b) →
      -- then every congruence on `A/α` other than equality relates `[a]` to `[b]`
      (∀ γ : Cong α.quotient, γ ≠ eqCong _ → γ.rel (α.proj a) (α.proj b)) ∧
      -- and there is a least one among them, the intersection of all of them
      ∃ μ : Cong α.quotient, μ ≠ eqCong _ ∧ (∀ γ : Cong α.quotient, γ ≠ eqCong _ → μ ≤ γ) ∧
        μ = inter {γ | γ ≠ eqCong _}) ∧
    -- if `a` and `b` are different, there is such an `α`, by Zorn's lemma
    (a ≠ b → ∃ α : Cong A, ¬ α.rel a b ∧ ∀ β : Cong A, α ≤ β → β ≠ α → β.rel a b) := by
  refine ⟨fun C ne chain h => ?_, fun α hα h => ⟨pair h, inter {γ | γ ≠ eqCong _}, fun e => ?_, fun γ hγ p q r => r γ hγ,
    rfl⟩, fun ne => ?_⟩
  · refine ⟨chainUnion C (fun α hα β hβ _ => chain α hα β hβ) ne, fun _ _ => Iff.rfl, ?_⟩
    rintro ⟨α, hα, r⟩
    exact h α hα r
  · have r : (inter {γ | γ ≠ eqCong α.quotient}).rel (α.proj a) (α.proj b) :=
      fun γ hγ => pair h γ hγ
    exact hα ((α.proj_eq a b).mp ((eq_eqCong_iff _).mp e _ _ r))
  · obtain ⟨α, hα⟩ := exists_maximal ne
    refine ⟨α, hα.1, fun β l hβ => ?_⟩
    by_contra k
    exact hβ (cong_le_antisymm (hα.2 k l) l)

end Arche.Developments.EightCases.Claim5

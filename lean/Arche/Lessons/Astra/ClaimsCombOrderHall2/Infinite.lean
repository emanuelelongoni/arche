import Arche.Lessons.Matchings.HallInfinite

namespace Arche.Lessons.Astra.ClaimsCombOrderHall2.Infinite
open Arche.Lessons.Matchings.HallInfinite
theorem bench :
    (∀ S : Finset ℕ, Nonempty (↥S ↪ ↥(⋃ i ∈ (S : Set ℕ), family i))) ∧
    (¬ ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i, f i ∈ family i) ∧
    (let D := {i : ℕ | 0 < i}
     0 ∉ D ∧ Set.InjOn id D ∧ (∀ i ∈ D, id i ∈ family i) ∧
       ∀ b ∈ family 0, ∃ i ∈ D, id i = b) := by
  refine ⟨fun S => witness.1 S,witness.2,by simp,Set.injOn_id _,?_,?_⟩
  · intro i hi
    simp [family,show i ≠ 0 from Nat.ne_of_gt hi]
  · intro b hb
    exact ⟨b,by simpa [family] using hb,rfl⟩

theorem infinite {A B : Type*} [DecidableEq B] (N : A → Finset B)
    (h : ∀ s : Finset A, s.card ≤ (s.biUnion N).card) :
    ∃ f : A → B, Function.Injective f ∧ ∀ a, f a ∈ N a :=
  compactMatching N h
end Arche.Lessons.Astra.ClaimsCombOrderHall2.Infinite

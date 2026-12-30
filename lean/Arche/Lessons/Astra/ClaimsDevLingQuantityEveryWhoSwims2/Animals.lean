import Mathlib
namespace Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims2.Animals

/-- A and B describe fish and swimmers among all possible animals.
D and D' list the animals present before and after the change. -/
def matters (E : Type*) (fish swims : Prop) : Prop :=
  ∃ A B D D' : Set E,
    (∀ x, ¬ (x ∈ D ↔ x ∈ D') → (x ∈ A ↔ fish) ∧ (x ∈ B ↔ swims)) ∧
    ¬ (D ∩ (A ∩ B) = ∅ ↔ D' ∩ (A ∩ B) = ∅)

lemma criterion (E : Type*) [Nonempty E] (fish swims : Prop) :
    matters E fish swims ↔ fish ∧ swims := by
  constructor
  · rintro ⟨A, B, D, D', h, change⟩
    by_contra hn
    apply change
    have eq : D ∩ (A ∩ B) = D' ∩ (A ∩ B) := by
      ext x
      by_cases hx : x ∈ A ∩ B
      · have he : x ∈ D ↔ x ∈ D' := by
          by_contra ne
          exact hn ⟨(h x ne).1.mp hx.1, (h x ne).2.mp hx.2⟩
        simp [hx, he]
      · simp only [Set.mem_inter_iff] at hx ⊢
        simp [hx]
    rw [eq]
  · rintro ⟨hf, hs⟩
    obtain ⟨x⟩ := ‹Nonempty E›
    exact ⟨Set.univ, Set.univ, ∅, {x}, by simp [hf, hs], by simp⟩

theorem only_region (E : Type*) [Nonempty E] :
    ¬ matters E True False ∧ matters E True True ∧
    ¬ matters E False True ∧ ¬ matters E False False := by
  simp [criterion]

end Arche.Lessons.Astra.ClaimsDevLingQuantityEveryWhoSwims2.Animals

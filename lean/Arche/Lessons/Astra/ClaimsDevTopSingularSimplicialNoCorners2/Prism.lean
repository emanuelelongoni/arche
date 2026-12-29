import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners2.Prism

def piece {n : ℕ} (i : Fin (n+1)) : Set (Fin (n+1) × Bool) :=
  {x | (x.2 = false ∧ x.1 ≤ i) ∨ (x.2 = true ∧ i ≤ x.1)}

lemma different (n : ℕ) : Function.Injective (@piece n) := by
  intro i j h
  have a : (i,false) ∈ piece j := by rw [← h]; exact Or.inl ⟨rfl,le_rfl⟩
  have b : (j,false) ∈ piece i := by rw [h]; exact Or.inl ⟨rfl,le_rfl⟩
  simp [piece] at a b
  exact le_antisymm a b

noncomputable def count (n : ℕ) := Nat.card (Set.range (@piece n))

lemma pieces (n : ℕ) : count n = n+1 := by
  unfold count
  rw [← Nat.card_congr (Equiv.ofInjective _ (different n))]
  simp

theorem prismCounts : count 1 = 2 ∧ count 2 = 3 ∧ count 4 = 5 := by
  simp [pieces]

end Arche.Lessons.Astra.ClaimsDevTopSingularSimplicialNoCorners2.Prism

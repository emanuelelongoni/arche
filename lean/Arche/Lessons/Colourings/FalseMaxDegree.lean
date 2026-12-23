import Mathlib

namespace Arche.Lessons.Colourings.FalseMaxDegree

abbrev Vertex := Fin 3

-- Edge i runs from i to i+1, with addition modulo three.
def incident (v i : Vertex) : Prop := v = i ∨ v = i + 1

def adjacent (v w : Vertex) : Prop :=
  ∃ i : Vertex, (v = i ∧ w = i + 1) ∨ (w = i ∧ v = i + 1)

instance (v w : Vertex) : Decidable (adjacent v w) := by
  unfold adjacent
  infer_instance

def proper {n : ℕ} (f : Vertex → Fin n) : Prop :=
  ∀ i j : Vertex, i ≠ j → (∃ v, incident v i ∧ incident v j) → f i ≠ f j

/-- comb.chromatic.false-max-degree.witness. The triangle has degree two
everywhere and requires exactly three edge colours. -/
theorem triangle :
    (∀ v : Vertex, (Finset.univ.filter (adjacent v)).card = 2) ∧
    (∀ n : ℕ, (∃ f : Vertex → Fin n, proper f) ↔ 3 ≤ n) := by
  have degree : ∀ v : Vertex, (Finset.univ.filter (adjacent v)).card = 2 := by decide
  have meet : ∀ i j : Vertex, ∃ v, incident v i ∧ incident v j := by
    unfold incident
    decide
  refine ⟨degree, fun n => ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf⟩
    have inj : Function.Injective f := by
      intro i j h
      by_contra ne
      exact hf i j ne (meet i j) h
    simpa [Vertex] using Fintype.card_le_of_injective f inj
  · intro hn
    exact ⟨Fin.castLE hn, fun _ _ h _ he => h (Fin.ext (congrArg (Fin.val (n := n)) he))⟩

end Arche.Lessons.Colourings.FalseMaxDegree

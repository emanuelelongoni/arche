import Mathlib

namespace Trial

open SimpleGraph

/-- From each of five points, two arrows go out (the two letters of the free
group). These are the arrows of the plan. -/
lemma arrows_count : Fintype.card (Fin 5 × Fin 2) = 10 := by decide

/-- A tree on five vertices has four edges: one for each vertex except a root. -/
lemma tree_four_edges {G : SimpleGraph (Fin 5)} (hG : G.IsTree) :
    G.edgeSet.ncard = 4 := by
  have h := hG.ncard_edgeSet_add_one
  simp at h
  omega

/-- Six arrows lie outside any spanning tree: `10 - 4 = 6`. -/
lemma six_outside : 10 - 4 = 6 := by decide

lemma outside_independent {G : SimpleGraph (Fin 5)} (hG : G.IsTree) :
    Fintype.card (Fin 5 × Fin 2) - G.edgeSet.ncard = 6 := by
  rw [arrows_count, tree_four_edges hG]

theorem main :
    Fintype.card (Fin 5 × Fin 2) = 10 ∧
    (∀ (G : SimpleGraph (Fin 5)), G.IsTree → G.edgeSet.ncard = 4) ∧
    10 - 4 = 6 ∧
    (∀ (G : SimpleGraph (Fin 5)), G.IsTree →
      Fintype.card (Fin 5 × Fin 2) - G.edgeSet.ncard = 6) := by
  exact ⟨arrows_count, fun G => tree_four_edges, six_outside, fun G => outside_independent⟩

end Trial

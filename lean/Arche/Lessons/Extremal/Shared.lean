import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic

/-!
# Triangles without common edges

An auxiliary lemma for the applications of the triangle removal lemma.
-/

open Finset

namespace Arche.Lessons.Extremal.Shared

/-- If no triangle is left after the removal of the edges in `S`, then a family of triangles
without common edges has at most `#S` members: each of them loses an edge, and these edges are
different. -/
lemma card_le_of_edge_disjoint {V ι : Type*} [DecidableEq V] {G : SimpleGraph V}
    (S : Finset (Sym2 V)) (hS : (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3)
    (T : Finset ι) (t : ι → Finset V) (ht : ∀ i ∈ T, G.IsNClique 3 (t i))
    (hdis : ∀ i ∈ T, ∀ j ∈ T, ∀ a b, a ≠ b → a ∈ t i → b ∈ t i → a ∈ t j → b ∈ t j → i = j) :
    #T ≤ #S := by
  have h : ∀ i ∈ T, ∃ e ∈ S, ∃ a b, a ≠ b ∧ a ∈ t i ∧ b ∈ t i ∧ e = s(a, b) := by
    intro i hi
    by_contra! hcon
    refine hS (t i) ⟨?_, (ht i hi).card_eq⟩
    intro a ha b hb hab
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨(ht i hi).isClique ha hb hab, fun he => hcon _ he a b hab ha hb rfl⟩
  rcases T.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  obtain ⟨_, _, a₀, _⟩ := h i₀ hi₀
  have : Nonempty V := ⟨a₀⟩
  have : Nonempty (Sym2 V) := ⟨s(a₀, a₀)⟩
  choose! f hf a b hab ha hb he using h
  refine card_le_card_of_injOn f hf fun i hi j hj hij => ?_
  have hi : i ∈ T := hi
  have hj : j ∈ T := hj
  have hs : s(a i, b i) = s(a j, b j) := by rw [← he i hi, ← he j hj]; exact hij
  rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hdis i hi j hj _ _ (hab i hi) (ha i hi) (hb i hi) (h1 ▸ ha j hj) (h2 ▸ hb j hj)
  · exact hdis i hi j hj _ _ (hab i hi) (ha i hi) (hb i hi) (h1 ▸ hb j hj) (h2 ▸ ha j hj)

end Arche.Lessons.Extremal.Shared

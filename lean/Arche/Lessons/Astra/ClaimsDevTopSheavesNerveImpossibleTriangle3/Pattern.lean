import Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle3.Stars
import Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle3.Tables
import Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle3.Rank

namespace Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle3.Pattern

open Tables Module LinearMap

variable {V : Type*} [LinearOrder V] (G : SimpleGraph V) (T : Finset (Triangle G))

/-- The subfaces of the listed vertices, edges and filled triangles. -/
def faces (s : Finset V) : Prop :=
  s.card ≤ 1 ∨ (∃ e : Edge G, s ⊆ {e.val.1,e.val.2}) ∨
    ∃ t ∈ T, s ⊆ {t.val.1,t.val.2.1,t.val.2.2}

theorem down (s t : Finset V) (h : s ⊆ t) (ht : faces G T t) : faces G T s := by
  rcases ht with a|⟨e,b⟩|⟨u,hu,b⟩
  · exact Or.inl ((Finset.card_le_card h).trans a)
  · exact Or.inr (Or.inl ⟨e,h.trans b⟩)
  · exact Or.inr (Or.inr ⟨u,hu,h.trans b⟩)

variable [Fintype V] [DecidableRel G.Adj]

theorem classes :
    Nonempty ((ker (curl G T) ⧸ range (grad G T)) ≃ₗ[ℤ]
      (Fin (Fintype.card (Edge G) - (Fintype.card V - Nat.card G.ConnectedComponent) -
        finrank ℤ (range (curl G T))) → ℤ)) := by
  rw [← ranks G T]
  exact Rank.quotient _ (saturated G T)

theorem count :
    (Fintype.card V - Nat.card G.ConnectedComponent) + finrank ℤ (range (curl G T)) ≤
      Fintype.card (Edge G) := by
  let := Fintype.ofFinite G.ConnectedComponent
  have k := (LinearEquiv.ofBijective _ (bij G T)).finrank_eq
  have a := Rank.rank_nullity (curl G T)
  have b := Rank.rank_nullity (grad G T)
  have c := (range (grad G T)).finrank_quotient_add_finrank
  rw [finrank_pi] at k a b
  rw [Nat.card_eq_fintype_card]
  omega

/-- The order just records each edge once. The result holds for any finite
number of vertices. The number of independent conditions is the rank of curl. -/
theorem certificate :
    Stars.Cover (faces G T) ∧
    (Fintype.card V - Nat.card G.ConnectedComponent) + finrank ℤ (range (curl G T)) ≤
      Fintype.card (Edge G) ∧
    Nonempty ((ker (curl G T) ⧸ range (grad G T)) ≃ₗ[ℤ]
      (Fin (Fintype.card (Edge G) - (Fintype.card V - Nat.card G.ConnectedComponent) -
        finrank ℤ (range (curl G T))) → ℤ)) :=
  ⟨Stars.cover _ (down G T) (fun v => Or.inl (by simp)), count G T, classes G T⟩

end Arche.Lessons.Astra.ClaimsDevTopSheavesNerveImpossibleTriangle3.Pattern

import Arche.Lessons.Matchings.Hall

namespace Arche.Lessons.Astra.ClaimsCombOrderHall2.Groups
open Finset Arche.Lessons.Matchings.Hall
theorem submodular {A B : Type*} [DecidableEq A] [DecidableEq B]
    (N : A → Finset B) (S T : Finset A) :
    ((S ∪ T).biUnion N).card + ((S ∩ T).biUnion N).card ≤
      (S.biUnion N).card + (T.biUnion N).card ∧
    (Enough N → (S.biUnion N).card = S.card → (T.biUnion N).card = T.card →
      ((S ∪ T).biUnion N).card = (S ∪ T).card ∧
      ((S ∩ T).biUnion N).card = (S ∩ T).card) := by
  have sub : (S ∩ T).biUnion N ⊆ S.biUnion N ∩ T.biUnion N := by
    intro b hb
    obtain ⟨a,ha,h⟩ := mem_biUnion.mp hb
    obtain ⟨u,v⟩ := mem_inter.mp ha
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨a,u,h⟩,mem_biUnion.mpr ⟨a,v,h⟩⟩
  have bound := Nat.add_le_add_left (card_le_card sub) (S.biUnion N ∪ T.biUnion N).card
  rw [card_union_add_card_inter,← union_biUnion] at bound
  refine ⟨bound,?_⟩
  intro h hs ht
  have := card_union_add_card_inter S T
  have u := h (S ∪ T)
  have v := h (S ∩ T)
  omega

/-- People in page order, Monday = 1 through Friday = 5. -/
def nights : Fin 5 → Finset ℕ := ![{1,2},{2},{1,2},{1,3,4,5},{2,4}]

theorem friends :
    ({0,1,2} : Finset (Fin 5)).biUnion nights = {1,2} ∧ ¬ Full nights := by
  refine ⟨by decide,fun h => ?_⟩
  have a := easy h {0,1,2}
  exact absurd a (by decide)

theorem weaker :
    (let N : Fin 2 → Finset ℕ := ![{1},{1}]
     (∀ i, (N i).Nonempty) ∧ ¬ Full N) ∧
    (let N : Fin 3 → Finset ℕ := ![{1,2},{1,2},{1,2}]
     (∀ i j, i ≠ j → (N i ∪ N j).card = 2) ∧ ¬ Full N) ∧
    (let N : Fin 3 → Finset ℕ := ![{1},{1},{2,3,4}]
     3 ≤ (univ.biUnion N).card ∧ ¬ Full N) := by
  refine ⟨⟨by decide,fun h => ?_⟩,⟨by decide,fun h => ?_⟩,⟨by decide,fun h => ?_⟩⟩
  · have a := easy h univ
    exact absurd a (by decide)
  · have a := easy h univ
    exact absurd a (by decide)
  · have a := easy h {0,1}
    exact absurd a (by decide)
end Arche.Lessons.Astra.ClaimsCombOrderHall2.Groups

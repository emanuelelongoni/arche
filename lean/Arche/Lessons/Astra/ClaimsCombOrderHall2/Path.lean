import Arche.Lessons.Matchings.Konig

namespace Arche.Lessons.Astra.ClaimsCombOrderHall2.Path
open Finset Arche.Lessons.Matchings.Konig
open scoped Classical
variable {A B : Type} [Fintype A]

def step (N : A → Finset B) (M : Edges A B) (a x : A) :=
  ∃ b ∈ N a, (x,b) ∈ M

theorem certificate (N : A → Finset B) (M : Edges A B) (r : A)
    (m : Match (fun a b => b ∈ N a) M) (root : Free M r)
    (maximal : ∀ L, Match (fun a b => b ∈ N a) L → L.card ≤ M.card) :
    let S := univ.filter (Relation.ReflTransGen (step N M) r)
    (∀ b ∈ S.biUnion N, ∃ x ∈ S, x ≠ r ∧ (x,b) ∈ M) ∧
    (S.biUnion N).card ≤ S.card - 1 := by
  intro S
  have reached {a} (ha : Relation.ReflTransGen (step N M) r a) :
      Z (fun a b => b ∈ N a) M a := by
    induction ha with
    | refl => exact ⟨_,.start root⟩
    | @tail a x _ e ih =>
      obtain ⟨L,p⟩ := ih
      obtain ⟨b,hb,i⟩ := e
      by_cases j : (x,b) ∈ L
      · exact ⟨_,.step p hb i j⟩
      exact (flip m p).2.2.2.2 _ i j
  have owner (b) (hb : b ∈ S.biUnion N) : ∃ x ∈ S, x ≠ r ∧ (x,b) ∈ M := by
    obtain ⟨a,ha,e⟩ := mem_biUnion.mp hb
    have reach := (mem_filter.mp ha).2
    by_cases h : ∃ x, (x,b) ∈ M
    · obtain ⟨x,i⟩ := h
      exact ⟨x,mem_filter.mpr ⟨mem_univ _, reach.tail ⟨b,e,i⟩⟩,root _ i,i⟩
    obtain ⟨L,p⟩ := reached reach
    obtain ⟨l,f,num,right,_⟩ := flip m p
    have g : ∀ q ∈ L, q.2 ≠ b := by
      intro q hq eq
      obtain ⟨⟨x,y⟩,i,t⟩ := right q hq
      have : y = b := t.trans eq
      subst y
      exact h ⟨x,i⟩
    have bound := maximal _ (extend l f g e)
    rw [card_insert_of_notMem (fun i => f _ i rfl),num] at bound
    omega
  refine ⟨owner,?_⟩
  let D := M.filter (fun p => p.1 ∈ S.erase r)
  have sub : S.biUnion N ⊆ D.image Prod.snd := by
    intro b hb
    obtain ⟨x,hx,ne,i⟩ := owner b hb
    exact mem_image.mpr ⟨(x,b),mem_filter.mpr ⟨i,mem_erase.mpr ⟨ne,hx⟩⟩,rfl⟩
  have hr : r ∈ S := mem_filter.mpr ⟨mem_univ _,.refl⟩
  rw [← card_erase_of_mem hr]
  exact ((card_le_card sub).trans card_image_le).trans
    (card_le_card_of_injOn Prod.fst (fun _ h => (mem_filter.mp h).2)
      (m.2.1.mono (filter_subset _ _)))
end Arche.Lessons.Astra.ClaimsCombOrderHall2.Path

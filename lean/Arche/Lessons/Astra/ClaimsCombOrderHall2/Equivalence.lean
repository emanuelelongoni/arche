import Arche.Lessons.Matchings.Konig
import Arche.Lessons.Matchings.Hall
namespace Arche.Lessons.Astra.ClaimsCombOrderHall2.Equivalence

noncomputable section
open Finset Arche.Lessons.Matchings.Konig Arche.Lessons.Matchings.Hall
open scoped Classical

/-- The sides are tagged by their positions. Covers are pairs L,R of
subsets and have size |L|+|R|, as for a disjoint union. -/
def K := ∀ (A B : Type) [Fintype A] [Fintype B] (E : A → B → Prop), Extrema E
def H := ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq B] (N : A → Finset B), Full N ↔ Enough N

lemma forward (hall : H) : K := by
  intro A B _ _ E
  let N (a : A) := univ.filter (E a)
  let cost (s : Finset A) := (univ \ s).card + (s.biUnion N).card
  obtain ⟨S,_,minS⟩ := exists_min_image univ cost univ_nonempty
  have cheap : cost S ≤ Fintype.card A := by simpa [cost] using minS ∅ (mem_univ _)
  let d := Fintype.card A - cost S
  let T (a : A) := (N a).disjSum (univ : Finset (Fin d))
  have enough : Enough T := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    have eq : s.biUnion T = (s.biUnion N).disjSum (univ : Finset (Fin d)) := by
      ext z
      cases z with
      | inl b => simp [T]
      | inr i => simp [T, show ∃ a, a ∈ s from ⟨x,hx⟩]
    rw [eq,card_disjSum,card_univ,Fintype.card_fin]
    have le := minS s (mem_univ _)
    change cost S ≤ (univ \ s).card + _ at le
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at le
    have := card_le_univ s
    unfold d
    omega
  obtain ⟨f,inj,mem⟩ := (hall _ _ T).mpr enough
  let M := univ.filter (fun p : A × B => f p.1 = Sum.inl p.2)
  have m : Match E M := by
    refine ⟨fun p hp => ?_,?_,?_⟩
    · have h := mem p.1
      rw [(mem_filter.mp hp).2] at h
      exact (mem_filter.mp (inl_mem_disjSum.mp h)).2
    · intro p hp q hq e
      apply Prod.ext e
      apply Sum.inl.inj (β := Fin d)
      rw [← (mem_filter.mp hp).2,← (mem_filter.mp hq).2,e]
    · intro p hp q hq e
      refine Prod.ext (inj ?_) e
      rw [(mem_filter.mp hp).2,(mem_filter.mp hq).2,e]
  have cov : Cover E (univ \ S) (S.biUnion N) := by
    intro a b h
    by_cases ha : a ∈ S
    · exact Or.inr (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    · exact Or.inl (by simp [ha])
  have sub : univ.image f ⊆ (M.image Prod.snd).disjSum (univ : Finset (Fin d)) := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    cases e : f a with
    | inl b => exact inl_mem_disjSum.mpr (mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩)
    | inr i => simp
  have size := card_le_card sub
  rw [card_image_of_injective _ inj,card_disjSum,card_image_of_injOn m.2.2,
    card_univ,card_univ,Fintype.card_fin] at size
  apply optimal
  refine ⟨M,_,_,m,cov,le_antisymm (weak m cov) ?_⟩
  change cost S ≤ M.card
  unfold d at size
  omega

lemma reverse (k : K) : H := by
  intro A B _ _ _ N
  refine ⟨easy,fun h => ?_⟩
  obtain ⟨M,L,R,m,c,eq,_⟩ := k A B (fun a b => b ∈ N a)
  have sub : (univ \ L).biUnion N ⊆ R := by
    intro b hb
    obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp hb
    exact (c a b ha').resolve_left (mem_sdiff.mp ha).2
  have le := (h _).trans (card_le_card sub)
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at le
  have all : M.image Prod.fst = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn m.2.1]
    have := card_le_univ (M.image Prod.fst)
    rw [card_image_of_injOn m.2.1] at this
    omega
  have partner (a : A) : ∃ b, (a,b) ∈ M := by
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp (all.symm ▸ mem_univ a : a ∈ M.image Prod.fst)
    exact ⟨y,hx⟩
  choose f hf using partner
  exact ⟨f, fun a b e => congrArg Prod.fst (m.2.2 (hf a) (hf b) e),fun a => m.1 _ (hf a)⟩

theorem certificate : H ↔ K := ⟨forward,reverse⟩
end
end Arche.Lessons.Astra.ClaimsCombOrderHall2.Equivalence

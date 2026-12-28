import Arche.Lessons.Matchings.Konig

namespace Arche.Lessons.Astra.LevelsAboveTreatises.BestKonig
open Finset Arche.Lessons.Matchings.Konig
open scoped Classical
variable {A B : Type} [Fintype A] [Fintype B]

/-- The alternating walk of Matchings.Konig, now started with an
arbitrary matching. Paths keep the matching after flipping each pair of
steps. A final step to a free light square augments by exactly one. -/
theorem step (E : A → B → Prop) (M : Edges A B) (m : Match E M) :
    (∃ N, Match E N ∧ N.card = M.card + 1) ∨
    (∃ L R, Cover E L R ∧ M.card = L.card + R.card) := by
  let L := univ.filter fun a => ¬ Z E M a
  let R := univ.filter fun b => ∃ a, Z E M a ∧ E a b
  by_cases h : ∃ b ∈ R, ∀ x, (x,b) ∉ M
  · obtain ⟨b,hb,free⟩ := h
    obtain ⟨a,⟨N,path⟩,e⟩ := (mem_filter.mp hb).2
    obtain ⟨n,f,num,right,_⟩ := flip m path
    have g : ∀ p ∈ N, p.2 ≠ b := by
      intro p hp eq
      obtain ⟨⟨x,y⟩,i,r⟩ := right p hp
      have : y = b := r.trans eq
      subst y
      exact free x i
    exact .inl ⟨_,extend n f g e,by rw [card_insert_of_notMem (fun i => f _ i rfl),num]⟩
  right
  push Not at h
  have hit : ∀ b ∈ R, ∃ x, (x,b) ∈ M ∧ Z E M x := by
    intro b hb
    obtain ⟨a,⟨N,path⟩,e⟩ := (mem_filter.mp hb).2
    obtain ⟨x,i⟩ := h b hb
    by_cases j : (x,b) ∈ N
    · exact ⟨x,i,_,Path.step path e i j⟩
    exact ⟨x,i,(flip m path).2.2.2.2 _ i j⟩
  have c : Cover E L R := by
    intro a b e
    by_cases ha : Z E M a
    · exact Or.inr (mem_filter.mpr ⟨mem_univ _,a,ha,e⟩)
    exact Or.inl (mem_filter.mpr ⟨mem_univ _,ha⟩)
  refine ⟨L,R,c,le_antisymm (weak m c) ?_⟩
  rw [← card_filter_add_card_filter_not (s := M) (fun p => ¬ Z E M p.1)]
  apply Nat.add_le_add
  · apply card_le_card_of_surjOn Prod.fst
    intro a ha
    have nr := (mem_filter.mp ha).2
    have nf : ¬ Free M a := fun f => nr ⟨_,Path.start f⟩
    unfold Free at nf
    push Not at nf
    obtain ⟨p,hp,eq⟩ := nf
    subst a
    exact ⟨p,mem_filter.mpr ⟨hp,nr⟩,rfl⟩
  · apply card_le_card_of_surjOn Prod.snd
    intro b hb
    obtain ⟨x,i,z⟩ := hit b hb
    exact ⟨(x,b),mem_filter.mpr ⟨i,not_not.mpr z⟩,rfl⟩

theorem certificate (E : A → B → Prop) :
    Extrema E ∧ ∀ M, Match E M →
      (∃ N, Match E N ∧ N.card = M.card + 1) ∨
      (∃ L R, Cover E L R ∧ M.card = L.card + R.card) := by
  refine ⟨optimal ?_, step E⟩
  obtain ⟨M,hm,hmax⟩ := exists_max_image (univ.filter (Match E)) card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Match,Set.InjOn]⟩⟩
  have m := (mem_filter.mp hm).2
  rcases step E M m with ⟨N,n,eq⟩ | ⟨L,R,c,eq⟩
  · have := hmax N (mem_filter.mpr ⟨mem_univ _,n⟩)
    omega
  · exact ⟨M,L,R,m,c,eq⟩
end Arche.Lessons.Astra.LevelsAboveTreatises.BestKonig

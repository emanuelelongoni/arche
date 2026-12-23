import Mathlib

namespace Arche.Lessons.Matroids.Rado
open Finset

variable {E : Type} [DecidableEq E]

structure Rank (E : Type) [DecidableEq E] where
  r : Finset E → ℕ
  bound : ∀ S, r S ≤ S.card
  mono : ∀ {S T}, S ⊆ T → r S ≤ r T
  sub : ∀ S T, r (S ∪ T) + r (S ∩ T) ≤ r S + r T

variable {I : Type} [Fintype I] [DecidableEq I] (M : Rank E)

def Good (A : I → Finset E) := ∀ J : Finset I, J.card ≤ M.r (J.biUnion A)

def cut (A : I → Finset E) (i : I) (x : E) (j : I) :=
  if j = i then (A j).erase x else A j

omit [Fintype I] in
lemma violation {A : I → Finset E} (h : Good M A) (i : I) (x : E)
    (bad : ¬ Good M (cut A i x)) :
    ∃ J : Finset I, i ∈ J ∧ M.r (J.biUnion (cut A i x)) < J.card := by
  unfold Good at bad
  push Not at bad
  obtain ⟨J,hJ⟩ := bad
  refine ⟨J, ?_, hJ⟩
  by_contra hi
  have eq : J.biUnion (cut A i x) = J.biUnion A := by
    apply biUnion_congr rfl
    intro j hj
    simp [cut, show j ≠ i by aesop]
  rw [eq] at hJ
  exact hJ.not_ge (h J)

omit [Fintype I] in
lemma prune {A : I → Finset E} (h : Good M A) (i : I) {x y : E} (ne : x ≠ y) :
    Good M (cut A i x) ∨ Good M (cut A i y) := by
  by_contra! bad
  obtain ⟨J,hj,p⟩ := violation M h i x bad.1
  obtain ⟨K,hk,q⟩ := violation M h i y bad.2
  let S := J.biUnion (cut A i x)
  let T := K.biUnion (cut A i y)
  have u : (J ∪ K).biUnion A ⊆ S ∪ T := by
    intro a ha
    obtain ⟨j,hj',ha'⟩ := mem_biUnion.mp ha
    simp only [S,T,mem_union,mem_biUnion]
    by_cases e : j = i
    · subst j
      by_cases ax : a = x
      · exact Or.inr ⟨i,hk,by simp [cut,show a ≠ y from ax ▸ ne,ha']⟩
      exact Or.inl ⟨i,hj,by simp [cut,ax,ha']⟩
    rcases mem_union.mp hj' with l|l
    · exact Or.inl ⟨j,l,by simp [cut,e,ha']⟩
    exact Or.inr ⟨j,l,by simp [cut,e,ha']⟩
  have v : ((J ∩ K).erase i).biUnion A ⊆ S ∩ T := by
    intro a ha
    obtain ⟨j,hj',ha'⟩ := mem_biUnion.mp ha
    simp only [mem_erase,mem_inter] at hj'
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨j,hj'.2.1,by simp [cut,hj'.1,ha']⟩,
      mem_biUnion.mpr ⟨j,hj'.2.2,by simp [cut,hj'.1,ha']⟩⟩
  have l := (h _).trans (M.mono u)
  have m := (h _).trans (M.mono v)
  have := M.sub S T
  have c := card_union_add_card_inter J K
  have d := card_erase_add_one (mem_inter.mpr ⟨hj,hk⟩)
  change M.r S < _ at p
  change M.r T < _ at q
  omega

/-- comb.matroids.rado.proof -/
theorem certificate (A : I → Finset E) :
    (∃ f : I → E, (∀ i, f i ∈ A i) ∧ Function.Injective f ∧
      M.r (univ.image f) = (univ.image f).card) ↔ Good M A := by
  constructor
  · rintro ⟨f,hf,inj,ind⟩ J
    have s : J.image f ⊆ univ.image f := image_mono f (subset_univ _)
    have t : J.image f ⊆ J.biUnion A := by
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact mem_biUnion.mpr ⟨i,hi,hf i⟩
    let D := univ.image f \ J.image f
    have b := M.sub (J.image f) D
    rw [show J.image f ∪ D = univ.image f from union_sdiff_of_subset s,ind] at b
    have size := card_le_card s
    have d : D.card = _ := card_sdiff_of_subset s
    have := M.bound D
    have := M.mono t
    have := card_image_of_injective J inj
    omega
  · intro h
    suffices ∀ B : I → Finset E, Good M B → (∀ i, B i ⊆ A i) →
        ∃ f : I → E, (∀ i, f i ∈ A i) ∧ Function.Injective f ∧
          M.r (univ.image f) = (univ.image f).card from this A h (fun _ => Subset.rfl)
    intro B
    induction B using WellFounded.induction (measure (fun B : I → Finset E => ∑ i, (B i).card)).wf with
    | h B ih =>
      intro hb sub
      by_cases big : ∃ i, 1 < (B i).card
      · obtain ⟨i,hi⟩ := big
        obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hi
        have aux : ∃ z ∈ B i, Good M (cut B i z) := by
          rcases prune M hb i ne with p|p
          · exact ⟨x,hx,p⟩
          exact ⟨y,hy,p⟩
        obtain ⟨z,hz,g⟩ := aux
        have le (j) : cut B i z j ⊆ B j := by unfold cut; split; exact erase_subset _ _; exact Subset.rfl
        refine ih (cut B i z) ?_ g (fun j => (le j).trans (sub j))
        exact sum_lt_sum (fun j _ => card_le_card (le j))
          ⟨i,mem_univ _,by simpa [cut] using card_erase_lt_of_mem hz⟩
      push Not at big
      have single (i) : ∃ x, B i = {x} := by
        have l := (hb {i}).trans (M.bound _)
        simp at l
        exact card_eq_one.mp (le_antisymm (big i) (card_pos.mpr l))
      choose f hf using single
      have l := hb univ
      rw [show univ.biUnion B = univ.image f by ext; simp [hf,eq_comm]] at l
      have eq := le_antisymm card_image_le (l.trans (M.bound _))
      exact ⟨f,fun i => sub i (by simp [hf]),fun _ _ he => (card_image_iff.mp eq) (mem_coe.mpr (mem_univ _)) (mem_coe.mpr (mem_univ _)) he,
        le_antisymm (M.bound _) (eq.le.trans l)⟩

end Arche.Lessons.Matroids.Rado

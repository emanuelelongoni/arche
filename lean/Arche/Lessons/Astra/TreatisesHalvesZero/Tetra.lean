import Arche.Lessons.Astra.TreatisesHalvesZero.Shared


namespace Arche.Lessons.Astra.TreatisesHalvesZero.Tetra

open Shared Finset

abbrev faces : Finset (Finset (Fin 4)) := powersetCard 3 univ

lemma side (x y : Fin 4) (h : x ≠ y) : (faces.filter ({x,y} ⊆ ·)).card = 2 := by
  revert x y
  decide

lemma together (x y : Fin 4) : ∃ t ∈ faces, x ∈ t ∧ y ∈ t := by
  revert x y
  decide

lemma three (v x y : Fin 4) : ∃ t ∈ faces, v ∈ t ∧ x ∈ t ∧ y ∈ t := by
  revert v x y
  decide

def tetra : Surface (Fin 4) where
  F := faces
  inhabited := ⟨{0,1,2}, by decide⟩
  tri := fun _ h => (mem_powersetCard.mp h).2
  twice := by
    intro e he _
    obtain ⟨x,y,h,rfl⟩ := card_eq_two.mp he
    exact side x y h
  connected := by
    intro p h _ _ x _ _ _ y _
    obtain ⟨t,ht,hx,hy⟩ := together x y
    exact h t ht x hx y hy
  link := by
    intro v p h _ _ _ x _ xv _ _ _ y _ yv
    obtain ⟨t,ht,hv,hx,hy⟩ := three v x y
    exact h t ht hv x hx xv y hy yv

example : tetra.V.card = 4 ∧ tetra.E.card = 6 ∧ tetra.F.card = 4 ∧ tetra.chi = 2 := by
  decide

end Arche.Lessons.Astra.TreatisesHalvesZero.Tetra

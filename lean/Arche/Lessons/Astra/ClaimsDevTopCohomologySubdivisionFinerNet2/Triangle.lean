import Arche.Lessons.SimplicialCohomology.Subdivision

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet2.Triangle
open Arche.Lessons.Simplicial.Chains Arche.Lessons.SimplicialCohomology.Subdivision
open Finset

def triangle : Complex (Fin 3) where
  faces := Set.univ
  empty := trivial
  down := fun _ _ => trivial

abbrev V := Finset (Fin 3)

def pieces (n : ℕ) : Finset (Finset V) :=
  ((univ.erase ∅).powersetCard n).filter fun t => ∀ a ∈ t, ∀ b ∈ t, a ⊆ b ∨ b ⊆ a

def forget : Simp triangle ↪ V := ⟨Subtype.val,Subtype.val_injective⟩

theorem identify (n : ℕ) : Nat.card (Face (bary triangle) n) = (pieces n).card := by
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
  let f : Face (bary triangle) n → ↥(pieces n) := fun t =>
    ⟨t.val.map forget, by
      rw [pieces,mem_filter,mem_powersetCard]
      refine ⟨⟨?_,(card_map _).trans t.property.2⟩,?_⟩
      · intro a ha
        obtain ⟨x,_,rfl⟩ := mem_map.mp ha
        exact mem_erase.mpr ⟨x.property.2.ne_empty,mem_univ _⟩
      · intro a ha b hb
        obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
        obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
        exact t.property.1 x hx y hy⟩
  apply Nat.card_congr (Equiv.ofBijective f _)
  constructor
  · intro a b he
    exact Subtype.ext (Finset.map_injective forget (congrArg (fun t : ↥(pieces n) => t.val) he))
  · rintro ⟨t,ht⟩
    obtain ⟨hp,hc⟩ := mem_filter.mp ht
    obtain ⟨hs,hcard⟩ := mem_powersetCard.mp hp
    let e : ↥t ↪ Simp triangle :=
      ⟨fun a => ⟨a.val,trivial,Finset.ne_empty_iff_nonempty.mp
        (mem_erase.mp (hs a.property)).1⟩,
        fun _ _ h => Subtype.ext (congrArg (fun x : Simp triangle => x.val) h)⟩
    refine ⟨⟨t.attach.map e,?_,by rw [card_map,card_attach,hcard]⟩,Subtype.ext ?_⟩
    · intro a ha b hb
      obtain ⟨x,_,rfl⟩ := mem_map.mp ha
      obtain ⟨y,_,rfl⟩ := mem_map.mp hb
      exact hc x.val x.property y.val y.property
    · change (t.attach.map e).map forget = t
      rw [map_map]
      ext a
      constructor
      · intro ha
        obtain ⟨x,_,rfl⟩ := mem_map.mp ha
        exact x.property
      · intro ha
        exact mem_map.mpr ⟨⟨a,ha⟩,mem_attach _ _,rfl⟩

set_option maxRecDepth 5000 in
theorem cut_one_triangle :
    Nat.card (Face (bary triangle) 1) = 7 ∧
    Nat.card (Face (bary triangle) 2) = 12 ∧
    Nat.card (Face (bary triangle) 3) = 6 ∧
    ((pieces 2).filter (fun t => univ ∈ t)).card = 6 ∧
    ((pieces 2).filter (fun t => univ ∉ t)).card = 6 ∧
    ((univ : Finset V).filter (fun s => s.card = 1)).card = 3 ∧
    ((univ : Finset V).filter (fun s => s.card = 2)).card = 3 ∧
    ((univ : Finset V).filter (fun s => s.card = 3)).card = 1 := by
  simp only [identify]
  decide +kernel

end Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet2.Triangle

import Arche.Lessons.Nilpotent.CoprimeOrdersCommute

namespace Arche.Lessons.Astra.NilpotentFiniteCharacterisation1.Pairs
open Arche.Lessons.Nilpotent.CoprimeOrdersCommute

theorem criterion (G : Type*) [Group G] [Finite G] :
    Group.IsNilpotent G ↔ ∀ x y : G, Group.IsNilpotent (Subgroup.closure ({x,y} : Set G)) := by
  constructor
  · intro _ x y
    infer_instance
  · intro h
    apply (sylowSubgroupsCentraliseEachOther G).mpr
    intro x y hxy
    let H := Subgroup.closure ({x,y} : Set G)
    let a : H := ⟨x,Subgroup.subset_closure (by simp)⟩
    let b : H := ⟨y,Subgroup.subset_closure (by simp)⟩
    have c : (orderOf a).Coprime (orderOf b) := by
      rw [← orderOf_injective H.subtype H.subtype_injective a,
          ← orderOf_injective H.subtype H.subtype_injective b]
      exact hxy
    exact ((sylowSubgroupsCentraliseEachOther H).mp (h x y) a b c).map H.subtype

end Arche.Lessons.Astra.NilpotentFiniteCharacterisation1.Pairs

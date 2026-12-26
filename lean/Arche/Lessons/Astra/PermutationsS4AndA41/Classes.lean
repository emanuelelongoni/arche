import Arche.Lessons.GroupProofs.Cosets.QuotientOrdersAndClasses


namespace Arche.Lessons.Astra.PermutationsS4AndA41.Classes

open Arche.Lessons.GroupProofs.Cosets.QuotientOrdersAndClasses

variable {G : Type*} [Group G]

def inside (H : Subgroup G) : Set (Set G) :=
  {C | (∃ x : G, C = cls x) ∧ C ⊆ H}

theorem certificate (H : Subgroup G) :
    (H.Normal ↔ ∃ A : Set G, (H : Set G) = ⋃ x ∈ A, cls x) ∧
    (Finite G → H.Normal →
      Nat.card H = ∑ᶠ C ∈ inside H, Nat.card C ∧
      cls (1 : G) = {1} ∧ ({1} : Set G) ∈ inside H ∧ Nat.card ({1} : Set G) = 1 ∧
      (∑ᶠ C ∈ inside H, Nat.card C) ∣ Nat.card G) ∧
    (∃ U : Set (Multiplicative (ZMod 4)),
      (∃ A : Set (Multiplicative (ZMod 4)), U = ⋃ x ∈ A, cls x) ∧ 1 ∈ U ∧ Nat.card U ∣ Nat.card (Multiplicative (ZMod 4)) ∧
      ¬ ∃ K : Subgroup (Multiplicative (ZMod 4)), (K : Set _) = U) := by
  obtain ⟨forward,back,example4⟩ := normal_union_of_classes (G := G)
  refine ⟨⟨fun h => ⟨H,?_⟩,fun ⟨A,h⟩ => back H A h⟩,?_,example4⟩
  · ext y
    rw [Set.mem_iUnion₂]
    refine ⟨fun hy => ⟨y,hy,mem_cls_self y⟩,?_⟩
    rintro ⟨x,hx,g,rfl⟩
    exact h.conj_mem x hx g
  · intro fin h
    obtain ⟨⟨_,_,idClass,idMem⟩,count,dvd⟩ := forward H h
    have eq : inside H = classesOf (H : Set G) := by
      ext C
      constructor
      · rintro ⟨⟨x,rfl⟩,sub⟩
        exact ⟨x,sub (mem_cls_self x),rfl⟩
      · rintro ⟨x,hx,rfl⟩
        refine ⟨⟨x,rfl⟩,?_⟩
        rintro _ ⟨g,rfl⟩
        exact h.conj_mem x hx g
    obtain ⟨hf,div⟩ := dvd fin
    have sum := (count hf).2.2.1
    rw [eq,← sum]
    exact ⟨rfl,idClass,idMem,by simp,div⟩

end Arche.Lessons.Astra.PermutationsS4AndA41.Classes

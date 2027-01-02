import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Relations
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Normal
import Mathlib
namespace Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Presentation
open Relations
open Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Seven

abbrev Shape := Fin 7 × Fin 3 × Option (Fin 7)
def form (s : Shape) : Pres :=
  gen 0 ^ s.1.val * gen 1 ^ s.2.1.val *
    (match s.2.2 with | none => 1 | some k => gen 2 * gen 0 ^ k.val)

theorem certificate :
    (∃ e : Pres ≃* L, e (gen 0) = a ∧ e (gen 1) = b ∧ e (gen 2) = c) ∧
    Function.Bijective form := by
  obtain ⟨f,ha,hb,hc⟩ := build check
  have sur : Function.Surjective f := MonoidHom.range_eq_top.mp
    (generates _ ⟨_,ha⟩ ⟨_,hc⟩)
  have gens : Subgroup.closure {gen 0,gen 1,gen 2} = ⊤ := by
    have e : Set.range gen = {gen 0,gen 1,gen 2} := by
      ext x
      simp [Set.mem_range,Fin.exists_fin_succ, eq_comm]
    rw [← e]
    exact PresentedGroup.closure_range_of words
  obtain ⟨r,s,u,v,w,z⟩ := valid
  have ontoForms : Function.Surjective form := by
    intro x
    obtain ⟨i,j,k,h⟩ := Normal.cover _ _ _ r s u v w z gens x
    exact ⟨⟨i,j,k⟩,h.symm⟩
  have size : Nat.card Shape = 168 := by simp [Shape,Nat.card_eq_fintype_card]
  have : Finite Pres := Finite.of_surjective form ontoForms
  have le : Nat.card Pres ≤ Nat.card Shape := Nat.card_le_card_of_surjective form ontoForms
  have eq := le.antisymm (by rw [size, ← psl]; exact Nat.card_le_card_of_surjective f sur)
  exact ⟨⟨MulEquiv.ofBijective f (sur.bijective_of_nat_card_le (by rw [eq,size,psl])),ha,hb,hc⟩,
    ontoForms.bijective_of_nat_card_le eq.ge⟩
end Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields2.Presentation

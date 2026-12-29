import Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared

/-! Step 6. The needed part of the class table of A₅. An odd transposition centralizing a double transposition keeps its class from splitting. -/

noncomputable section
namespace Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.DoubleSwap

open Set Function Subgroup
open Arche.Lessons.Astra Arche.Lessons.PGroups
open Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2 Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.Shared


open Equiv Equiv.Perm

abbrev A := alternatingGroup (Fin 5)
abbrev d : A := ⟨swap 0 1 * swap 2 3, by rw [mem_alternatingGroup]; decide⟩

theorem type_d : d.val.cycleType = {2,2} := by decide +kernel

theorem type_of_involution (x : A) (hx : orderOf x = 2) : x.val.cycleType = {2,2} := by
  have n := (order_val x).trans hx
  obtain ⟨m,e⟩ := cycleType_prime_order (σ := x.val) (by rw [n]; decide)
  rw [n] at e
  have le := sum_cycleType_le x.val
  rw [e,Multiset.sum_replicate,Fintype.card_fin] at le
  simp only [smul_eq_mul] at le
  have small : m = 0 ∨ m = 1 := by omega
  rcases small with rfl|rfl
  · have s := mem_alternatingGroup.mp x.property
    rw [sign_of_cycleType,e] at s
    exact absurd s (by decide)
  · rw [e]; rfl

theorem lift_conj {x : Perm (Fin 5)} (hx : x.cycleType = {2,2}) :
    ∃ g : A, g.val*d.val*g.val⁻¹ = x := by
  obtain ⟨g,eg⟩ := isConj_iff.mp (isConj_of_cycleType_eq (type_d.trans hx.symm))
  rcases Int.units_eq_one_or (sign g) with h|h
  · exact ⟨⟨g,mem_alternatingGroup.mpr h⟩,eg⟩
  let s : Perm (Fin 5) := swap 0 1
  have even : g*s ∈ A := mem_alternatingGroup.mpr (by
    rw [map_mul,h,show sign s = -1 by decide]; simp)
  have comm : s*d.val = d.val*s := by decide
  refine ⟨⟨g*s,even⟩,?_⟩
  change g*s*d.val*(g*s)⁻¹ = x
  rw [mul_assoc g s d.val,comm,← eg]
  group

theorem all (x : A) (hx : orderOf x = 2) : IsConj d x := by
  obtain ⟨g,e⟩ := lift_conj (type_of_involution x hx)
  exact isConj_iff.mpr ⟨g,Subtype.ext e⟩

theorem class_card : (conjugatesOf d).ncard = 15 := by
  let S := (Finset.univ : Finset (Perm (Fin 5))).filter fun x => x.cycleType = {2,2}
  have sized : S.card = 15 := by
    unfold S
    rw [card_of_cycleType]
    decide
  have eq : Subtype.val '' (conjugatesOf d) = (S : Set (Perm (Fin 5))) := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      have e := isConj_iff_cycleType_eq.mp (conj_map A.subtype (show IsConj d a from ha))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm.trans type_d⟩
    · intro h
      obtain ⟨g,e⟩ := lift_conj (Finset.mem_filter.mp h).2
      exact ⟨g*d*g⁻¹,isConj_iff.mpr ⟨g,rfl⟩,e⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,eq,
    Set.ncard_coe_finset,sized]

theorem converse (x : A) (hx : orderOf x = 2) : Nat.card (C x) = 4 := by
  have size : Nat.card A = 60 := by rw [nat_card_alternatingGroup,Nat.card_fin]; decide
  have m := orbit d
  rw [class_card,size] at m
  rw [← cardC (all x hx)]
  omega

end Arche.Lessons.Astra.GrpSmallSimpleSmallGapsAlgebra2.DoubleSwap

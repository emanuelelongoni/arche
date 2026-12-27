import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Tags
import Arche.Lessons.Astra.ClassificationOrderCompleteness1.Dihedral

namespace Arche.Lessons.Astra.ClassificationOrderCompleteness1.Shared

open Arche.Lessons.Astra.ClassificationOrderCompleteness1.Action Arche.Lessons.Products.SemidirectOrderTwelve Subgroup
open scoped SemidirectProduct

variable {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 12)
  (N : Sylow 3 G) [N.toSubgroup.Normal] (P : Sylow 2 G)

include hG N in
lemma split {T : Type} [Group T] (β : P ≃* T) :
    ∃ φ : T →* MulAut (C 3), Nonempty (G ≃* C 3 ⋊[φ] T) := by
  have h : N.toSubgroup.IsComplement' P.toSubgroup := by
    apply isComplement'_of_coprime
    · rw [Count.card3 hG N,Count.card2 hG P,hG]
    · rw [Count.card3 hG N,Count.card2 hG P]; decide
  have cyc := isCyclic_of_prime_card (Count.card3 hG N)
  let α : N ≃* C 3 :=
    (zmodMulEquivOfGenerator cyc.exists_generator.choose_spec (Count.card3 hG N)).symm
  exact ⟨_,⟨(SemidirectProduct.mulEquivSubgroup h).symm.trans
    (SemidirectProduct.congr' α β)⟩⟩

include hG N in
lemma cyclicRow (cyc : IsCyclic P) : Nonempty (P ≃* C 4) ∧
    ((IsMulCommutative G ∧ Nonempty (G ≃* C 12)) ∨
    (¬ IsMulCommutative G ∧ Nonempty (G ≃* QuaternionGroup 3))) := by
  let β : P ≃* C 4 :=
    (zmodMulEquivOfGenerator cyc.exists_generator.choose_spec (Count.card2 hG P)).symm
  refine ⟨⟨β⟩,?_⟩
  obtain ⟨φ,he⟩ := split hG N P β
  obtain ⟨i,rfl⟩ := actions.1.surjective φ
  obtain ⟨e⟩ := he
  fin_cases i
  · let f := e.trans row1
    exact .inl ⟨f.isMulCommutative.mpr inferInstance,⟨f⟩⟩
  · let f := e.trans row2
    exact .inr ⟨fun h => Tags.table.2.2.1.2.2.mp
      (isMulCommutative_iff.mp (f.isMulCommutative.mp h)),⟨f⟩⟩

local instance (φ : V →* MulAut (C 3)) : DecidableEq (C 3 ⋊[φ] V) :=
  SemidirectProduct.equivProd.injective.decidableEq

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
lemma twoFlips (i : V) (hi : i ≠ 1) : Nonempty (C 3 ⋊[byKlein i] V ≃* DihedralGroup 6) := by
  have test : ∀ j : V, j ≠ 1 → ∃ w : V, w ≠ 1 ∧ w ≠ j.swap ∧
      let α : C 3 ⋊[byKlein j] V := ⟨.ofAdd 1,j.swap*w⟩
      let β : C 3 ⋊[byKlein j] V := ⟨1,w⟩
      α^2 = 1 ∧ α ≠ 1 ∧ β^2 = 1 ∧ β ≠ 1 ∧ (α*β)^6 = 1 ∧
        ∀ k : Fin 6, 0 < k.val → (α*β)^k.val ≠ 1 := by decide +kernel
  obtain ⟨w,_,_,h⟩ := test i hi
  let α : C 3 ⋊[byKlein i] V := ⟨.ofAdd 1,i.swap*w⟩
  let β : C 3 ⋊[byKlein i] V := ⟨1,w⟩
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact Dihedral.two (n := 6) (α := α) (β := β) (by decide)
    (by rw [Nat.card_congr SemidirectProduct.equivProd,Nat.card_eq_fintype_card]; decide)
    (orderOf_eq_prime a b) (orderOf_eq_prime c d)
    ((orderOf_eq_iff (by decide : 0 < 6)).mpr ⟨e,fun k hk => f ⟨k,hk⟩⟩)

include hG N in
lemma kleinRow (nc : ¬ IsCyclic P) : Nonempty (P ≃* V) ∧
    ((IsMulCommutative G ∧ Nonempty (G ≃* C 6 × C 2)) ∨
    (¬ IsMulCommutative G ∧ Nonempty (G ≃* DihedralGroup 6))) := by
  have := model
  have : IsKleinFour P := ⟨Count.card2 hG P,
    (not_isCyclic_iff_exponent_eq_prime Nat.prime_two (Count.card2 hG P)).mp nc⟩
  obtain ⟨β⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := P) (G₂ := V)
  refine ⟨⟨β⟩,?_⟩
  obtain ⟨φ,he⟩ := split hG N P β
  obtain ⟨i,rfl⟩ := actions.2.1.surjective φ
  obtain ⟨e⟩ := he
  by_cases hi : i = 1
  · subst i
    let f := e.trans row3
    exact .inl ⟨f.isMulCommutative.mpr inferInstance,⟨f⟩⟩
  · obtain ⟨g⟩ := twoFlips i hi
    let f := e.trans g
    exact .inr ⟨fun h => Tags.table.2.2.2.2.2.2.mp
      (isMulCommutative_iff.mp (f.isMulCommutative.mp h)),⟨f⟩⟩

end Arche.Lessons.Astra.ClassificationOrderCompleteness1.Shared

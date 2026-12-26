import Arche.Drills.Claims.AlternatingFour
import Arche.Lessons.CertFour.PermSmall.Shared

namespace Arche.Lessons.Astra.ZooAlternatingGroupA41.Classes

open Equiv Equiv.Perm
open Arche.Drills.Claims.AlternatingFour (A4 card_a4 order_c order_d three_cycles)
open Arche.Lessons.CertFour.PermSmall.Shared (VA mem_VA mem_V card_VA card_S4)

abbrev x := Arche.Drills.Claims.AlternatingFour.c
abbrev a := Arche.Drills.Claims.AlternatingFour.d
def b : A4 := ⟨swap 0 2 * swap 1 3, mem_alternatingGroup.mpr (by decide +kernel)⟩
def c : A4 := ⟨swap 0 3 * swap 1 2, mem_alternatingGroup.mpr (by decide +kernel)⟩
def D : Finset A4 := {a,b,c}
def K : Finset A4 := {x,
  ⟨[0,3,1].formPerm, mem_alternatingGroup.mpr (by decide +kernel)⟩,
  ⟨[0,2,3].formPerm, mem_alternatingGroup.mpr (by decide +kernel)⟩,
  ⟨[1,3,2].formPerm, mem_alternatingGroup.mpr (by decide +kernel)⟩}
def K' : Finset A4 := {x⁻¹,
  ⟨[0,1,3].formPerm, mem_alternatingGroup.mpr (by decide +kernel)⟩,
  ⟨[0,3,2].formPerm, mem_alternatingGroup.mpr (by decide +kernel)⟩,
  ⟨[1,2,3].formPerm, mem_alternatingGroup.mpr (by decide +kernel)⟩}
abbrev C {G : Type*} [Group G] (g : G) := Subgroup.centralizer ({g} : Set G)
abbrev P : Subgroup A4 := MulAction.stabilizer A4 (3 : Fin 4)

def Claim : Prop :=
  Nat.card A4 = 12 ∧ D.card = 3 ∧ Nat.card {g : A4 // g.val.IsThreeCycle} = 8 ∧
  (∀ g : A4, (g ∈ D ↔ g.val.cycleType = {2,2}) ∧
    (g ∈ D → orderOf g = 2) ∧ (g.val.IsThreeCycle → orderOf g = 3) ∧
    (g = 1 ∨ g ∈ D ∨ g ∈ K ∨ g ∈ K') ∧ (g.val.IsThreeCycle ↔ g ∈ K ∨ g ∈ K')) ∧
  conjugatesOf (1 : A4) = {1} ∧ conjugatesOf a = ↑D ∧
  conjugatesOf x = ↑K ∧ conjugatesOf x⁻¹ = ↑K' ∧
  K' = K.image Inv.inv ∧ Disjoint K K' ∧
  (∀ i : Fin 4, (∃! g : A4, g ∈ K ∧ g.val i = i) ∧ (∃! g : A4, g ∈ K' ∧ g.val i = i)) ∧
  C a = VA ∧ C x = P ∧ P = Subgroup.zpowers x ∧
  (conjugatesOf (1 : A4)).ncard = 1 ∧ (conjugatesOf a).ncard = 3 ∧
  (conjugatesOf x).ncard = 4 ∧ (conjugatesOf x⁻¹).ncard = 4 ∧
  Subgroup.center A4 = ⊥

lemma listV (g : A4) : g ∈ VA ↔ g = 1 ∨ g = a ∨ g = b ∨ g = c := by
  rw [mem_VA, mem_V]
  simp only [Subtype.ext_iff]
  rfl

lemma two : ∀ g : A4, g ∈ D ↔ g.val.cycleType = {2,2} := by decide +kernel

lemma fourK : K.card = 4 := by decide +kernel

lemma relabel (g : A4) : g ∈ K ↔ ∃ v : A4, v ∈ VA ∧ v * x * v⁻¹ = g := by
  simp only [listV]
  revert g
  decide +kernel

lemma doubleRelabel (g : A4) : g ∈ D ↔ ∃ i : Fin 3, x ^ i.val * a * (x ^ i.val)⁻¹ = g := by
  revert g
  decide +kernel

lemma doubleClass : conjugatesOf a = ↑D := by
  ext g
  change IsConj a g ↔ g ∈ D
  rw [isConj_iff]
  constructor
  · rintro ⟨v,rfl⟩
    rw [two]
    change (v.val * a.val * v.val⁻¹).cycleType = _
    rw [cycleType_conj]
    decide +kernel
  · intro h
    obtain ⟨i,hi⟩ := (doubleRelabel _).mp h
    exact ⟨_,hi⟩

lemma product {G : Type*} [Group G] (g : G) :
    (conjugatesOf g).ncard * Nat.card (C g) = Nat.card G := by
  rw [← Subgroup.index_centralizer_eq_ncard]
  exact (C g).index_mul_card

lemma powers {G : Type*} [Group G] {g : G} (h : Nat.card (C g) = orderOf g)
    [Finite G] : C g = Subgroup.zpowers g := by
  symm
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr
    (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  rw [Nat.card_zpowers,h]

#check Subgroup.orderOf_coe
#check MulAction.mem_stabilizer_iff
#check IsConj.inv
#check Set.ncard_eq_one
#check Fintype.bijective_iff_injective_and_card
#check Nat.bijective_iff_injective_and_card

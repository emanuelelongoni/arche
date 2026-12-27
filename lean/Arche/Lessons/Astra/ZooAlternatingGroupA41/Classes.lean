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
def K' : Finset A4 := {⟨[0,2,1].formPerm, mem_alternatingGroup.mpr (by decide +kernel)⟩,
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

lemma p_eq : P = Subgroup.zpowers x := by
  symm
  apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr
    (MulAction.mem_stabilizer_iff.mpr (by decide +kernel)))
  rw [Nat.card_zpowers,order_c]
  change Nat.card {g : A4 // g.val 3 = 3} ≤ 3
  rw [Nat.card_eq_fintype_card]
  decide +kernel

lemma central_a (h : conjugatesOf a = ↑D) : C a = VA := by
  have hh := product a
  rw [h,Set.ncard_coe_finset,show D.card = 3 by decide +kernel,card_a4] at hh
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · intro g hg
    rw [Subgroup.mem_centralizer_singleton_iff]
    change g * a = a * g
    rcases (listV g).mp hg with rfl|rfl|rfl|rfl <;> decide +kernel
  · rw [card_VA]
    exact le_of_eq (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hh)

lemma inverse : K' = K.image Inv.inv := by decide +kernel

lemma invClass (hk : conjugatesOf x = ↑K) : conjugatesOf x⁻¹ = ↑K' := by
  ext g
  rw [inverse,Finset.mem_coe, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨v,rfl⟩ := isConj_iff.mp (show IsConj x⁻¹ g from h)
    refine ⟨v*x*v⁻¹,?_,conj_inv⟩
    change v*x*v⁻¹ ∈ (↑K : Set A4)
    rw [← hk]
    exact isConj_iff.mpr ⟨v,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    have hc : y ∈ conjugatesOf x := by rw [hk]; exact hy
    obtain ⟨v,rfl⟩ := isConj_iff.mp (show IsConj x y from hc)
    exact isConj_iff.mpr ⟨v,conj_inv.symm⟩

lemma cover : ∀ g : A4, (g = 1 ∨ g ∈ D ∨ g ∈ K ∨ g ∈ K') ∧
    (g.val.IsThreeCycle ↔ g ∈ K ∨ g ∈ K') := by
  simp only [IsThreeCycle]
  decide +kernel

lemma finish (hd : conjugatesOf a = ↑D) (hk : conjugatesOf x = ↑K) : Claim := by
  have hi := invClass hk
  have h1 : conjugatesOf (1 : A4) = {1} := by
    ext g
    change IsConj 1 g ↔ g = 1
    simp [isConj_iff,eq_comm]
  have cd : (conjugatesOf a).ncard = 3 := by rw [hd,Set.ncard_coe_finset]; decide +kernel
  have ck : (conjugatesOf x).ncard = 4 := by rw [hk,Set.ncard_coe_finset,fourK]
  have ci : (conjugatesOf x⁻¹).ncard = 4 := by rw [hi,Set.ncard_coe_finset]; decide +kernel
  have cx := product x
  rw [ck,card_a4] at cx
  have hx : C x = P := by rw [p_eq]; apply powers; rw [order_c]; omega
  refine ⟨card_a4,by decide +kernel,three_cycles.1,fun g =>
    ⟨two g,?_,fun h => (Subgroup.orderOf_coe g).symm.trans h.orderOf,cover g⟩,
    h1,hd,hk,hi,inverse,?_,?_,central_a hd,hx,p_eq,Set.ncard_eq_one.mpr ⟨_,h1⟩,cd,ck,ci,?_⟩
  · intro hg
    rw [← Subgroup.orderOf_coe, ← lcm_cycleType,(two _).mp hg]
    rfl
  · rw [Finset.disjoint_left]
    decide +kernel
  · have hkf : ∀ i : Fin 4, (K.filter fun g => g.val i = i).card = 1 ∧
        (K'.filter fun g => g.val i = i).card = 1 := by decide +kernel
    have unique (L : Finset A4) (i : Fin 4) (h : (L.filter fun g => g.val i = i).card = 1) :
        ∃! g : A4, g ∈ L ∧ g.val i = i := by
      obtain ⟨g,hg⟩ := Finset.card_eq_one.mp h
      have hm0 : g ∈ L.filter (fun t => t.val i = i) := by rw [hg]; simp
      refine ⟨g, Finset.mem_filter.mp hm0,fun y hy => ?_⟩
      have hm : y ∈ L.filter (fun t => t.val i = i) := Finset.mem_filter.mpr hy
      rwa [hg, Finset.mem_singleton] at hm
    exact fun i => ⟨unique _ _ (hkf i).1,unique _ _ (hkf i).2⟩
  · refine eq_bot_iff.mpr fun g hg => ?_
    have e : (conjugatesOf g).ncard = 1 := by
      refine Set.ncard_eq_one.mpr ⟨g,?_⟩
      ext y
      change IsConj g y ↔ y = g
      rw [isConj_iff]
      simp [Subgroup.mem_center_iff.mp hg,eq_comm]
    have ne (z : A4) (hz : (conjugatesOf z).ncard ≠ 1) (hm : g ∈ conjugatesOf z) : False :=
      hz ((isConj_iff_conjugatesOf_eq.mp hm) ▸ e)
    rcases (cover g).1 with h|h|h|h
    · exact h
    · exact (ne a (by omega) (by rw [hd];exact h)).elim
    · exact (ne x (by omega) (by rw [hk];exact h)).elim
    · exact (ne x⁻¹ (by omega) (by rw [hi];exact h)).elim

-- In S₄ every three-cycle is a conjugate. Its centralizer already consists of its powers.
lemma inS (t : A4) (ht : t.val.IsThreeCycle) : C t.val = Subgroup.zpowers t.val := by
  have he : conjugatesOf t.val = {g : Perm (Fin 4) | g.IsThreeCycle} := by
    ext g
    change IsConj _ _ ↔ _
    rw [isConj_iff_cycleType_eq,ht.cycleType]
    exact eq_comm
  have h8 : ({g : Perm (Fin 4) | g.IsThreeCycle} : Set _).ncard = 8 := by
    rw [← Nat.card_coe_set_eq]
    change Nat.card {g : Perm (Fin 4) // g.cycleType = {3}} = 8
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have h := product t.val
  rw [he,h8,card_S4] at h
  apply powers
  rw [ht.orderOf]
  omega

lemma inA (t : A4) (ht : t.val.IsThreeCycle) : C t = Subgroup.zpowers t := by
  have he : (C t.val) = (Subgroup.zpowers t).map A4.subtype := by
    rw [inS t ht, MonoidHom.map_zpowers]; rfl
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr
    (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
  intro g hg
  have h : g.val ∈ C t.val := Subgroup.mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val (show g*t = t*g from Subgroup.mem_centralizer_singleton_iff.mp hg))
  rw [he] at h
  obtain ⟨y,hy,hy'⟩ := h
  exact (show y = g from Subtype.ext hy') ▸ hy

theorem byCentralizers : Claim := by
  apply finish doubleClass
  have h := product x
  rw [inA x (by unfold IsThreeCycle; decide +kernel), Nat.card_zpowers, order_c,card_a4] at h
  symm
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · intro g hg
    obtain ⟨v,_,he⟩ := (relabel g).mp hg
    exact isConj_iff.mpr ⟨v,he⟩
  · rw [Set.ncard_coe_finset,fourK]; omega

-- Distinct cosets V, Vx, Vx² give the normal forms v x^k.
lemma forms (g : A4) : ∃ v : A4, v ∈ VA ∧ ∃ i : Fin 3, v * x ^ i.val = g := by
  let f : VA × Fin 3 → A4 := fun p => p.1.val * x ^ p.2.val
  have diff : ∀ i j : Fin 3, x ^ i.val * (x ^ j.val)⁻¹ ∈ VA → i = j := by
    simp only [listV]
    decide +kernel
  have hi : Function.Injective f := by
    rintro ⟨v,i⟩ ⟨w,j⟩ (e : v.val * x ^ i.val = w.val * x ^ j.val)
    have h : x ^ i.val * (x ^ j.val)⁻¹ = v.val⁻¹ * w.val := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc,e,mul_inv_cancel_right]
    have hij := diff i j (by rw [h];exact VA.mul_mem (VA.inv_mem v.property) w.property)
    subst j
    exact Prod.ext (Subtype.ext (mul_right_cancel e)) rfl
  have hf := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi,by rw [Nat.card_prod,card_VA,card_a4,Nat.card_fin]⟩
  obtain ⟨⟨v,i⟩,he⟩ := hf.2 g
  exact ⟨v,v.property,i,he⟩

theorem byKlein : Claim := by
  apply finish
  · ext g
    change IsConj a g ↔ g ∈ D
    rw [isConj_iff,doubleRelabel]
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨v,hv,i,rfl⟩ := forms w
      let z := x ^ i.val * a * (x ^ i.val)⁻¹
      have hz := (doubleRelabel z).mpr ⟨i,rfl⟩
      have commute : ∀ u t : A4, u ∈ VA → t ∈ D → u * t = t * u := by
        simp only [listV]
        decide +kernel
      refine ⟨i,?_⟩
      change z = _
      calc z = v * z * v⁻¹ := by rw [commute _ _ hv hz, mul_inv_cancel_right]
           _ = _ := by unfold z; group
    · rintro ⟨i,hi⟩
      exact ⟨_,hi⟩
  · ext g
    change IsConj x g ↔ g ∈ K
    rw [isConj_iff,relabel]
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨v,hv,i,rfl⟩ := forms w
      exact ⟨v,hv,by group⟩
    · rintro ⟨v,_,he⟩
      exact ⟨v,he⟩
end Arche.Lessons.Astra.ZooAlternatingGroupA41.Classes

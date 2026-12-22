import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Arche.Developments.ActionsClassEquationConjugatingItself.Check08

open Finset Subgroup
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def cl (a : G) := univ.image fun g : G => g*a*g⁻¹

lemma carrier (a : G) : (cl a : Set G) = conjugatesOf a := by
  ext x
  change x ∈ cl a ↔ IsConj a x
  simp [cl, isConj_iff]

lemma size (a : G) : (cl a).card = (centralizer {a}).index := by
  rw [index_centralizer_eq_ncard, ← carrier, Set.ncard_coe_finset]

lemma self (a : G) : a ∈ cl a :=
  mem_image.mpr ⟨1, mem_univ _, by simp⟩

lemma single (a : G) : (cl a).card = 1 ↔ a ∈ center G := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h g
    obtain ⟨b,hb⟩ := card_eq_one.mp h
    have ha := self a
    rw [hb, mem_singleton] at ha
    have hg : g*a*g⁻¹ ∈ cl a := mem_image_of_mem _ (mem_univ g)
    rw [hb, mem_singleton, ← ha, mul_inv_eq_iff_eq_mul] at hg
    exact hg
  · intro h
    apply card_eq_one.mpr
    refine ⟨a, Finset.ext fun x => ?_⟩
    simp [cl, h, mul_assoc, eq_comm]


def classes (G : Type*) [Group G] [Fintype G] [DecidableEq G] :=
  univ.image (cl (G := G))

lemma member (a : G) : cl a ∈ classes G := mem_image_of_mem _ (mem_univ _)

lemma ones :
    ((classes G).filter fun t => t.card = 1).card = Nat.card (center G) := by
  classical
  let f : center G → Finset G := fun z => {z.val}
  have eq : ((classes G).filter fun t => t.card = 1) = univ.image f := by
    ext t
    rw [mem_filter]
    constructor
    · rintro ⟨ht,h⟩
      obtain ⟨a,_,rfl⟩ := mem_image.mp ht
      obtain ⟨b,hb⟩ := card_eq_one.mp h
      have ha := self a
      rw [hb, mem_singleton] at ha
      exact mem_image.mpr ⟨⟨a,(single a).mp h⟩,mem_univ _,by change ({a} : Finset G) = cl a; rw [hb,ha]⟩
    · intro ht
      obtain ⟨z,_,rfl⟩ := mem_image.mp ht
      obtain ⟨b,hb⟩ := card_eq_one.mp ((single z.val).mpr z.property)
      have ha := self z.val
      rw [hb, mem_singleton] at ha
      exact ⟨mem_image.mpr ⟨z.val,mem_univ _,by rw [hb]; simp [f,ha]⟩,card_singleton _⟩
  rw [eq, card_image_of_injective _ (show Function.Injective f from by
    intro x y h
    exact Subtype.ext (by simpa [f] using h)), card_univ, Nat.card_eq_fintype_card]
open DihedralGroup
abbrev D := DihedralGroup 4
def elements : Finset D := {r 0,r 1,r 2,r 3,sr 0,sr 1,sr 2,sr 3}

lemma allD : (Finset.univ : Finset D) = elements := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, DihedralGroup.card]
  decide

lemma dClasses : classes D = {{1},{r 2},{r 1,r 3},{sr 0,sr 2},{sr 1,sr 3}} := by
  unfold classes cl
  simp only [allD]
  decide +kernel

def sizes (G : Type*) [Group G] [Fintype G] [DecidableEq G] :=
  (classes G).val.map Finset.card

lemma centreCount : (sizes G).count 1 = Nat.card (center G) := by
  rw [sizes, Multiset.count_map, ← ones, ← Finset.filter_val]
  simp [eq_comm]
  rfl

lemma bound {n : ℕ} (hn : n ∈ sizes G) (h : 1 < n) :
    n ∣ Nat.card G ∧ 2*n ≤ (center G).index := by
  obtain ⟨t,ht,rfl⟩ := Multiset.mem_map.mp hn
  obtain ⟨a,_,rfl⟩ := mem_image.mp (show t ∈ classes G from ht)
  have ne : (center G).relIndex (centralizer {a}) ≠ 1 := by
    intro he
    have ha := relIndex_eq_one.mp he (mem_centralizer_singleton_iff.mpr (Commute.refl a))
    exact h.ne' ((single a).mpr ha)
  have hp : 0 < (center G).relIndex (centralizer {a}) := by
    change 0 < (subgroupOf (center G) (centralizer {a})).index
    exact index_pos
  rw [size]
  refine ⟨index_dvd_card _, ?_⟩
  rw [← relIndex_mul_index (center_le_centralizer ({a} : Set G))]
  exact Nat.mul_le_mul_right _ (by omega)

lemma abelian : sizes (Multiplicative (ZMod 8)) = {1,1,1,1,1,1,1,1} := by
  have h := centreCount (G := Multiplicative (ZMod 8))
  have hc : Nat.card (Multiplicative (ZMod 8)) = 8 := by
    rw [Nat.card_eq_fintype_card]; exact ZMod.card 8
  rw [Subgroup.center_eq_top, Subgroup.card_top, hc] at h
  have he : Multiset.replicate 8 1 ≤ sizes (Multiplicative (ZMod 8)) :=
    Multiset.le_count_iff_replicate_le.mp h.ge
  apply Eq.symm
  apply Multiset.eq_of_le_of_card_le he
  rw [sizes, Multiset.card_map, Multiset.card_replicate]
  exact card_image_le.trans (by rw [card_univ, ← Nat.card_eq_fintype_card, hc])

theorem certificate (hG : Nat.card G = 8) :
    Nat.card D = 8 ∧ sizes D = {1,1,2,2,2} ∧
    Nat.card (Multiplicative (ZMod 8)) = 8 ∧
    sizes (Multiplicative (ZMod 8)) = {1,1,1,1,1,1,1,1} ∧
    sizes G ≠ {1,1,1,1,2,2} ∧ sizes G ≠ {1,1,2,4} ∧
    sizes G ≠ {1,3,4} ∧ sizes G ≠ {2,2,2,2} := by
  refine ⟨DihedralGroup.nat_card, ?_, ?_, abelian, ?_, ?_, ?_, ?_⟩
  · rw [sizes, dClasses]; decide +kernel
  · rw [Nat.card_eq_fintype_card]; exact ZMod.card 8
  · intro e
    have z := (center G).index_mul_card
    rw [← centreCount, e, hG] at z
    have b := (bound (G := G) (n := 2) (by rw [e]; simp) (by decide)).2
    simp at z
    omega
  · intro e
    have z := (center G).index_mul_card
    rw [← centreCount, e, hG] at z
    have b := (bound (G := G) (n := 4) (by rw [e]; simp) (by decide)).2
    simp at z
    omega
  · intro e
    have b := (bound (G := G) (n := 3) (by rw [e]; simp) (by decide)).1
    omega
  · intro e
    have h := centreCount (G := G)
    rw [e] at h
    have : 0 < Nat.card (center G) := Nat.card_pos
    have z : Nat.card (center G) = 0 := h.symm.trans (by decide)
    omega

#print axioms certificate

end Arche.Developments.ActionsClassEquationConjugatingItself.Check08

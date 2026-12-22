import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Arche.Developments.ActionsClassEquationConjugatingItself.Check06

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

theorem certificate (a : G) :
    (cl a).card ∣ Nat.card G ∧
    ((classes G).filter fun t => t.card = 1).card ∣ Nat.card G ∧
    (cl a).card ∣ (center G).index ∧
    ¬ (classes D).card ∣ Nat.card D ∧
    ¬ ((classes D).filter fun t => 1 < t.card).card ∣ Nat.card D := by
  rw [size, ones, dClasses, Nat.card_eq_fintype_card (α := D), DihedralGroup.card]
  exact ⟨index_dvd_card _, card_subgroup_dvd_card _, index_dvd_of_le (center_le_centralizer _),
    by decide, by decide⟩

#print axioms certificate

end Arche.Developments.ActionsClassEquationConjugatingItself.Check06

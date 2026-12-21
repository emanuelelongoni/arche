import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace Arche.Developments.ActionsClassEquationConjugatingItself.Check04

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

def big (G : Type*) [Group G] [Fintype G] [DecidableEq G] :=
  (classes G).filter fun t => 1 < t.card

lemma partition :
    Nat.card G = ∑ t ∈ classes G, t.card := by
  rw [Nat.card_eq_fintype_card, ← card_univ, card_eq_sum_card_image cl]
  apply sum_congr rfl
  intro t ht
  obtain ⟨a,_,rfl⟩ := mem_image.mp ht
  congr 1
  ext x
  rw [mem_filter, and_iff_right (mem_univ _), eq_comm, ← Finset.coe_inj,
    carrier, carrier, ← isConj_iff_conjugatesOf_eq]
  rw [← Finset.mem_coe, carrier]
  rfl

lemma splitSum :
    Nat.card G = Nat.card (center G) + ∑ t ∈ big G, t.card := by
  rw [partition, ← sum_filter_add_sum_filter_not (classes G) (fun t => t.card = 1)]
  congr 1
  · rw [← ones, card_eq_sum_ones]
    exact sum_congr rfl fun t ht => (mem_filter.mp ht).2
  · unfold big
    congr 1
    apply filter_congr
    intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    have := card_pos.mpr (show (cl a).Nonempty from ⟨a,self a⟩)
    omega

lemma equation (rep : Finset G → G) (h : ∀ t ∈ big G, cl (rep t) = t) :
    Nat.card G = Nat.card (center G) + ∑ t ∈ big G, (centralizer {rep t}).index := by
  rw [splitSum]
  congr 1
  exact sum_congr rfl fun t ht => by rw [← size, h t ht]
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
open DihedralGroup
abbrev P := DihedralGroup 5
def pentagon : Finset P := {r 0,r 1,r 2,r 3,r 4,sr 0,sr 1,sr 2,sr 3,sr 4}

lemma allP : (Finset.univ : Finset P) = pentagon := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, DihedralGroup.card]
  decide

lemma pClasses : classes P = {{1},{r 1,r 4},{r 2,r 3},{sr 0,sr 1,sr 2,sr 3,sr 4}} := by
  unfold classes cl
  simp only [allP]
  decide +kernel

lemma empty_iff : (big G).card = 0 ↔ ∀ a b : G, a*b = b*a := by
  constructor
  · intro h a b
    apply mem_center_iff.mp ((single b).mp _) a
    have pos := card_pos.mpr (show (cl b).Nonempty from ⟨b,self b⟩)
    by_contra hn
    have hm : cl b ∈ big G := mem_filter.mpr ⟨member _,by omega⟩
    rw [card_eq_zero.mp h] at hm
    exact notMem_empty _ hm
  · intro h
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨ht,hc⟩ := mem_filter.mp ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact hc.ne' ((single a).mpr (mem_center_iff.mpr fun b => h b a))

abbrev C := Multiplicative (ZMod 2)
abbrev V := C × C

-- Evaluate each replacement on the actual class partition. For a class of
-- size m, the centraliser has order n/m and its index over the centre is
-- (n/m)/z, by Lagrange twice.
def wrong (n : ℕ) (ts : Finset (Finset G)) : Prop :=
  let z := (ts.filter fun t => t.card = 1).card
  let large := ts.filter fun t => 1 < t.card
  let rest := ∑ t ∈ large, t.card
  z + z ≠ n ∧ z + (∑ t ∈ ts, t.card) ≠ n ∧
  1 + rest ≠ n ∧ n/z + rest ≠ n ∧
  large.Nonempty ∧ (∀ t ∈ large, n/t.card + rest ≠ n) ∧
  z + (∑ t ∈ large, n/t.card) ≠ n ∧ z + large.card * (n/z) ≠ n

lemma replacements (a : G) :
    Nat.card G / (cl a).card = Nat.card (centralizer {a}) ∧
    Nat.card G / (cl a).card / Nat.card (center G) =
      (center G).relIndex (centralizer {a}) := by
  have hc := (centralizer ({a} : Set G)).index_mul_card
  have hz := relIndex_mul_card (H := center G) (K := centralizer {a})
  rw [inf_eq_left.mpr (center_le_centralizer _)] at hz
  rw [size, ← hc, Nat.mul_div_cancel_left _ index_pos]
  exact ⟨rfl, by rw [← hz, Nat.mul_div_cancel _ Nat.card_pos]⟩

theorem certificate (rep : Finset G → G) (h : ∀ t ∈ big G, cl (rep t) = t) :
    (Nat.card G = Nat.card (center G) + ∑ t ∈ big G, (centralizer {rep t}).index) ∧
    ((big G).card = 0 ↔ ∀ a b : G, a*b = b*a) ∧
    (∀ a : G, Nat.card G / (cl a).card = Nat.card (centralizer {a}) ∧
      Nat.card G / (cl a).card / Nat.card (center G) =
        (center G).relIndex (centralizer {a})) ∧
    (center G).index = Nat.card G / Nat.card (center G) ∧
    ((classes G).filter fun t => t.card = 1).card = Nat.card (center G) ∧
    wrong (Nat.card D) (classes D) ∧
    (let z := ((classes P).filter fun t => t.card = 1).card
     z + (∑ t ∈ big P, Nat.card P / t.card / z) ≠ Nat.card P) ∧
    (big V).card = 0 ∧ Nat.card V = 4 ∧ ¬ IsCyclic V := by
  refine ⟨equation rep h, empty_iff, replacements, index_eq_card_div _, ones, ?_, ?_, empty_iff.mpr mul_comm, ?_, ?_⟩
  · rw [dClasses, DihedralGroup.nat_card]
    unfold wrong
    dsimp only
    repeat' apply And.intro
    all_goals decide +kernel
  · unfold big
    rw [pClasses, DihedralGroup.nat_card]
    decide +kernel
  · have hc : Nat.card C = 2 := by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2
    rw [Nat.card_prod, hc]
  · intro hc
    have h' := coprime_card_of_isCyclic_prod C C
    have h2 : Nat.card C = 2 := by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2
    rw [h2] at h'
    exact (by decide : ¬ Nat.Coprime 2 2) h'

#print axioms certificate

end Arche.Developments.ActionsClassEquationConjugatingItself.Check04

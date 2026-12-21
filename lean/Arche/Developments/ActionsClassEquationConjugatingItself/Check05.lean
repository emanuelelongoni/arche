import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

namespace Arche.Developments.ActionsClassEquationConjugatingItself.Check05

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

theorem certificate (rep : Finset G → G) (h : ∀ t ∈ big G, cl (rep t) = t) :
    Nat.card G = ∑ t ∈ classes G, t.card ∧
    (∀ a : G, (cl a).card = 1 ↔ a ∈ center G) ∧
    ((classes G).filter fun t => t.card = 1).card = Nat.card (center G) ∧
    Nat.card G = Nat.card (center G) + ∑ t ∈ big G, t.card ∧
    (∀ a g : G, g*a*g⁻¹ = a ↔ g ∈ centralizer ({a} : Set G)) ∧
    (∀ t ∈ big G, t.card = (centralizer {rep t}).index) ∧
    Nat.card G = Nat.card (center G) + ∑ t ∈ big G, (centralizer {rep t}).index :=
  ⟨partition, single, ones, splitSum, fun a g => by
    rw [mul_inv_eq_iff_eq_mul, mem_centralizer_singleton_iff]; rfl, fun t ht => by rw [← size, h t ht], equation rep h⟩

#print axioms certificate

end Arche.Developments.ActionsClassEquationConjugatingItself.Check05

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

namespace Arche.Developments.ActionsClassEquationConjugatingItself.Check03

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

theorem certificate (a : G) :
    (cl a).card * Nat.card (centralizer {a}) = Nat.card G ∧
    (Nat.card G = 24 → Nat.card (centralizer {a}) = 8 → (cl a).card = 3) ∧
    (Nat.card G = 8 → (cl a).card = 2 → Nat.card (centralizer {a}) = 4) ∧
    (Nat.card G = 12 → a ∈ center G → (cl a).card = 1) ∧
    (Nat.card G = 12 → (cl a).card = 4 → Nat.card (centralizer {a}) = 3) := by
  have h := (centralizer ({a} : Set G)).index_mul_card
  rw [← size] at h
  refine ⟨h, ?_, ?_, fun _ => (single a).mpr, ?_⟩ <;>
    intro hG hx <;> rw [hG, hx] at h <;> omega

#print axioms certificate

end Arche.Developments.ActionsClassEquationConjugatingItself.Check03

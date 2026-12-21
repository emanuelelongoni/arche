import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace Arche.Developments.ActionsClassEquationConjugatingItself.Check07

open DihedralGroup
abbrev D := DihedralGroup 4
def elements : Finset D := {r 0,r 1,r 2,r 3,sr 0,sr 1,sr 2,sr 3}

lemma allD : (Finset.univ : Finset D) = elements := by
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, DihedralGroup.card]
  decide

def subgroup (t : Finset D) :=
  1 ∈ t ∧ ∀ x ∈ t, x⁻¹ ∈ t ∧ ∀ y ∈ t, x*y ∈ t
def invariant (t : Finset D) :=
  ∀ x ∈ t, ∀ g ∈ (Finset.univ : Finset D), g*x*g⁻¹ ∈ t

theorem certificate :
    (subgroup {1,r 2} ∧ invariant {1,r 2}) ∧
    (subgroup {1,sr 0} ∧ ¬ invariant {1,sr 0}) ∧
    (subgroup {1,r 1,r 2,r 3} ∧ invariant {1,r 1,r 2,r 3}) ∧
    (subgroup {1,r 2,sr 0,sr 2} ∧ invariant {1,r 2,sr 0,sr 2}) ∧
    (¬ subgroup {1,r 1,r 3} ∧ invariant {1,r 1,r 3}) := by
  unfold subgroup invariant
  rw [allD]
  repeat' apply And.intro
  all_goals decide +kernel

#print axioms certificate

end Arche.Developments.ActionsClassEquationConjugatingItself.Check07

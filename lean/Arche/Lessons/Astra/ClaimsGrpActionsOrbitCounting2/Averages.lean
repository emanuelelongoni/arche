import Mathlib
import Arche.Lessons.Catalogue.Actions.OrbitsAndPairs

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting2.Averages
noncomputable section

open MulAction Arche.Lessons.Catalogue.Actions.OrbitsAndPairs
open scoped Classical
variable (G X : Type*) [Group G] [Fintype G] [MulAction G X]

theorem letters [Fintype X] [Nonempty X] :
    1 / (Nat.card (Equiv.Perm X) : ℚ) *
      ∑ g : Equiv.Perm X, (Nat.card (fixedBy X g) : ℚ) = 1 :=
  ((orbitsOnPairs (G := Equiv.Perm X) (X := X)).2.2.2.2
    ⟨fun x y => ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩⟩ inferInstance).1

theorem pairs [Finite X] :
    1 / (Nat.card G : ℚ) * ∑ g : G, (Nat.card (fixedBy X g) : ℚ) ^ 2 =
      Nat.card (orbitRel.Quotient G (X × X)) :=
  (orbitsOnPairs (G := G) (X := X)).2.1.symm

theorem variance [Fintype X] [Nontrivial X] :
    1 / (Nat.card (Equiv.Perm X) : ℚ) *
      ∑ g : Equiv.Perm X, (Nat.card (fixedBy X g) : ℚ) ^ 2 = 2 ∧
    1 / (Nat.card (Equiv.Perm X) : ℚ) *
      ∑ g : Equiv.Perm X, ((Nat.card (fixedBy X g) : ℚ) - 1) ^ 2 = 1 := by
  have tr : IsPretransitive (Equiv.Perm X) X :=
    ⟨fun x y => ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩⟩
  have h := (orbitsOnPairs (G := Equiv.Perm X) (X := X)).2.2.2
  have two := (h.1 tr (Finite.one_lt_card_iff_nontrivial.mpr inferInstance)).2.mpr
  have r : Nat.card (orbitRel.Quotient (Equiv.Perm X) (X × X)) = 2 := by
    apply two
    intro x y u v hxy huv
    let s := Equiv.swap x u
    have e : s x = u := Equiv.swap_apply_left x u
    have ne : u ≠ s y := e ▸ s.injective.ne hxy
    refine ⟨s.trans (Equiv.swap (s y) v), ?_, Equiv.swap_apply_left _ _⟩
    change Equiv.swap (s y) v (s x) = u
    rw [e, Equiv.swap_apply_of_ne_of_ne ne huv]
  rw [pairs, (h.2 tr inferInstance).2, r]
  norm_num


end
end Arche.Lessons.Astra.ClaimsGrpActionsOrbitCounting2.Averages

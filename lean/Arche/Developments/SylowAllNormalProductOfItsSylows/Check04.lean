import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Nat.Squarefree

namespace Arche.Developments.SylowAllNormalProductOfItsSylows.Check04

/-- Every Sylow subgroup of `G` is cyclic. -/
def SylowCyclic (G : Type*) [Group G] : Prop :=
  ∀ p : ℕ, p.Prime → ∀ P : Sylow p G, IsCyclic P

/-- A finite group whose Sylow subgroups are all cyclic is cyclic if it is nilpotent (the keyed
answer; it also refutes the last option). The group of all permutations of three things has cyclic
Sylow subgroups, and it is neither nilpotent nor cyclic, which refutes the first two options and
shows the second half of the keyed one. -/
theorem certificate :
    (∀ (G : Type*) [Group G] [Finite G], SylowCyclic G → Group.IsNilpotent G → IsCyclic G) ∧
    SylowCyclic (Equiv.Perm (Fin 3)) ∧ ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) ∧
    ¬ IsCyclic (Equiv.Perm (Fin 3)) := by
  have notNil : ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) := by
    intro h
    have a : orderOf (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    have b : orderOf (finRotate 3) = 3 := orderOf_eq_prime (by decide) (by decide)
    have c := h.commute_of_orderOf_coprime (x := (Equiv.swap 0 1 : Equiv.Perm (Fin 3)))
      (y := finRotate 3) (by rw [a, b]; decide)
    exact absurd c.eq (by decide)
  refine ⟨fun G _ _ h hn => ?_, ?_, notNil, fun h => notNil ?_⟩
  · have : IsZGroup G := (isZGroup_iff G).mpr h
    infer_instance
  · refine (isZGroup_iff _).mp (IsZGroup.of_squarefree ?_)
    rw [Nat.card_perm, Nat.card_fin]
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 2)).mpr
      ⟨Nat.prime_three.prime.squarefree, Nat.prime_two.prime.squarefree⟩
  · let := h.commGroup
    infer_instance

end Arche.Developments.SylowAllNormalProductOfItsSylows.Check04

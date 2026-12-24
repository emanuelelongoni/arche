import Mathlib

namespace Arche.Lessons.Permutations.PrimitiveWithATransposition

open Equiv Equiv.Perm MulAction

/-- Source: grp.permutations.primitive-with-a-transposition.
With at least two points (Nontrivial), IsPreprimitive means transitivity and only
trivial blocks, equivalently only the two trivial invariant partitions. Mathlib
also allows empty blocks and counts them as trivial. We use Mathlib's Jordan
theorems here, without formalising either of the atom's two proofs. -/
theorem primitiveCycles {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : Subgroup (Perm α)) (h : IsPreprimitive G α) :
    ((∃ g ∈ G, IsSwap g) → G = ⊤) ∧
    ((∃ g ∈ G, IsThreeCycle g) → alternatingGroup α ≤ G ∧
      (G = alternatingGroup α ∨ G = ⊤)) := by
  constructor
  · rintro ⟨g, hg, hs⟩
    exact subgroup_eq_top_of_isPreprimitive_of_isSwap_mem h g hs hg
  · rintro ⟨g, hg, hc⟩
    have le := alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem h hc hg
    have maximal : IsCoatom (alternatingGroup α) :=
      Subgroup.isCoatom_of_index_prime (by rw [alternatingGroup.index_eq_two]; decide)
    exact ⟨le, (eq_or_lt_of_le le).imp Eq.symm (fun lt => maximal.2 G lt)⟩

/-- Source: grp.permutations.false-primitive-with-a-prime-cycle.witness.
finRotate 5 sends 0 to 1, then 2, 3, 4 and back to 0. -/
theorem primeWitness :
    let C := Subgroup.zpowers (finRotate 5)
    IsPreprimitive C (Fin 5) ∧ Nat.card C = 5 ∧
    (∃ g ∈ C, g.IsCycle ∧ g.supportFinset.card = 5) ∧ ¬ alternatingGroup (Fin 5) ≤ C := by
  intro C
  have hc : IsCycle (finRotate 5) := isCycle_finRotate
  have hs : (finRotate 5).supportFinset.card = 5 := by
    rw [supportFinset_finRotate, Finset.card_univ, Fintype.card_fin]
  have size : Nat.card C = 5 := by
    rw [show C = Subgroup.zpowers (finRotate 5) from rfl, Nat.card_zpowers, hc.orderOf, hs]
  have trans : IsPretransitive C (Fin 5) := by
    rw [isPretransitive_iff_base (0 : Fin 5)]
    intro x
    refine ⟨⟨finRotate 5 ^ x.val, Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _⟩, ?_⟩
    change (finRotate 5 ^ x.val) 0 = x
    fin_cases x <;> decide
  refine ⟨IsPreprimitive.of_prime_card (by rw [Nat.card_fin]; decide), size,
    ⟨finRotate 5, Subgroup.mem_zpowers _, hc, hs⟩, ?_⟩
  intro le
  have bound := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective le)
  rw [size, nat_card_alternatingGroup, Nat.card_fin] at bound
  exact (by decide : ¬ Nat.factorial 5 / 2 ≤ 5) bound

/-- Source: grp.permutations.false-transitive-with-a-3-cycle-contains-an.witness.
The two classes of equal quotient by three are {0,1,2} and {3,4,5}.
Preserving and reflecting this relation allows exchange of the two parts. -/
def W : Subgroup (Perm (Fin 6)) where
  carrier := {g | ∀ i j, (g i).val / 3 = (g j).val / 3 ↔ i.val / 3 = j.val / 3}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {g h} hg hh i j => (hg (h i) (h j)).trans (hh i j)
  inv_mem' := by
    intro g hg i j
    simpa using (hg (g⁻¹ i) (g⁻¹ j)).symm

/-- Source: grp.permutations.false-transitive-with-a-3-cycle-contains-an.witness.
Move 0 to x by exchanging blocks if necessary, then swapping within a block. -/
private def move (x : Fin 6) : Perm (Fin 6) :=
  if x.val < 3 then swap 0 x else swap 3 x * (swap 0 3 * swap 1 4 * swap 2 5)

/-- Source: grp.permutations.false-transitive-with-a-3-cycle-contains-an.witness.
The internal cycle belongs to W and the crossing cycle is even but excluded.
The three-cycle implication above then rules out primitivity. -/
theorem partitionWitness :
    IsPretransitive W (Fin 6) ∧ (∃ g ∈ W, IsThreeCycle g) ∧
    ¬ IsPreprimitive W (Fin 6) ∧ ¬ alternatingGroup (Fin 6) ≤ W := by
  have trans : IsPretransitive W (Fin 6) := by
    rw [isPretransitive_iff_base (0 : Fin 6)]
    intro x
    have hm : move x ∈ W := by
      change ∀ i j, (move x i).val / 3 = (move x j).val / 3 ↔ i.val / 3 = j.val / 3
      revert x
      decide
    refine ⟨⟨move x, hm⟩, ?_⟩
    change move x 0 = x
    exact (by decide : ∀ y, move y 0 = y) x
  have inside : ∃ g ∈ W, IsThreeCycle g := by
    refine ⟨swap 0 2 * swap 0 1, ?_, isThreeCycle_swap_mul_swap_same (by decide)
      (by decide) (by decide)⟩
    change ∀ i j, ((swap 0 2 * swap 0 1 : Perm (Fin 6)) i).val / 3 =
      ((swap 0 2 * swap 0 1 : Perm (Fin 6)) j).val / 3 ↔ i.val / 3 = j.val / 3
    decide
  have excludes : ¬ alternatingGroup (Fin 6) ≤ W := by
    intro le
    have cross : IsThreeCycle (swap 0 3 * swap 0 1 : Perm (Fin 6)) :=
      isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
    have bad := le cross.mem_alternatingGroup
    exact (by decide : ¬ ((swap 0 3 * swap 0 1 : Perm (Fin 6)) 0).val / 3 =
      ((swap 0 3 * swap 0 1 : Perm (Fin 6)) 1).val / 3) ((bad 0 1).mpr (by decide))
  exact ⟨trans, inside, fun hp => excludes (((primitiveCycles W hp).2 inside).1), excludes⟩

end Arche.Lessons.Permutations.PrimitiveWithATransposition

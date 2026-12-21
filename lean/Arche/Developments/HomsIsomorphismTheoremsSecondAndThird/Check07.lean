import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Arche.Developments.HomsIsomorphismTheoremsSecondAndThird.Check07
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

open DihedralGroup QuotientGroup
abbrev D := DihedralGroup 6
abbrev S := Equiv.Perm (Fin 4)
def rotations : Finset D := {1,r 1,r 2,r 3,r 4,r 5}
def half : Finset D := {1,r 3}
open Equiv in
def V : Finset S := {1,swap 0 1 * swap 2 3,swap 0 2 * swap 1 3,swap 0 3 * swap 1 2}

noncomputable def orders {G : Type} [Group G] (N M : Subgroup G) [N.Normal] :=
  (Nat.card (G ⧸ N), Nat.card (M.map (mk' N)), Nat.card ((G ⧸ N) ⧸ M.map (mk' N)))

lemma finiteRow {G : Type} [Group G] [Finite G] (N M : Subgroup G) [N.Normal]
    (h : N ≤ M) (a : N.index = 6) (b : M.index = 2) : orders N M = (6,3,2) := by
  have c := M.index_map_eq (mk'_surjective N) (by rwa [ker_mk'])
  rw [b] at c
  have d := (M.map (mk' N)).index_mul_card
  rw [c, ← N.index_eq_card, a] at d
  unfold orders
  rw [← Subgroup.index_eq_card, ← Subgroup.index_eq_card, a, c, show Nat.card (M.map (mk' N)) = 3 by omega]

lemma size {G : Type} [Group G] (A : Subgroup G) (s : Finset G) (e : (A : Set G) = s) :
    Nat.card A = s.card := by
  change Nat.card (↥(A : Set G)) = _
  rw [e]
  exact Nat.card_eq_finsetCard s

open AddSubgroup in
theorem certificate :
    (let N := zmultiples (30 : ℤ)
     let M := zmultiples (6 : ℤ)
     let B := M.map (QuotientAddGroup.mk' N)
     (Nat.card (ℤ ⧸ N), Nat.card B, Nat.card ((ℤ ⧸ N) ⧸ B)) = (30,5,6)) ∧
    (∀ (N M : Subgroup D) [N.Normal], (N : Set D) = half → (M : Set D) = rotations →
      orders N M = (6,3,2)) ∧
    (∀ (N : Subgroup S) [N.Normal], (N : Set S) = V →
      orders N (alternatingGroup (Fin 4)) = (6,3,2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N M B
    have h : N ≤ M := by
      exact zmultiples_le.mpr (Int.mem_zmultiples_iff.mpr (by decide))
    have c := M.index_map_eq (QuotientAddGroup.mk'_surjective N)
      (by rwa [QuotientAddGroup.ker_mk'])
    have a : N.index = 30 := Int.index_zmultiples _
    have b : M.index = 6 := Int.index_zmultiples _
    change B.index = M.index at c
    rw [b] at c
    have d := B.index_mul_card
    rw [c, ← N.index_eq_card, a] at d
    rw [← N.index_eq_card, ← B.index_eq_card, c, a, show Nat.card B = 5 by omega]
  · intro N M _ hn hm
    have h : N ≤ M := by
      change (N : Set D) ⊆ M
      rw [hn,hm]
      exact Finset.coe_subset.mpr (by decide)
    apply finiteRow N M h
    · rw [Subgroup.index_eq_card_div, size N half hn, Nat.card_eq_fintype_card]; decide
    · rw [Subgroup.index_eq_card_div, size M rotations hm, Nat.card_eq_fintype_card]; decide
  · intro N _ hn
    have h : N ≤ alternatingGroup (Fin 4) := by
      change (N : Set S) ⊆ _
      rw [hn]
      exact (by decide : ∀ x ∈ V, x.sign = 1)
    apply finiteRow N _ h
    · rw [Subgroup.index_eq_card_div, size N V hn, Nat.card_eq_fintype_card, Fintype.card_perm]; decide
    · exact alternatingGroup.index_eq_two
#print axioms certificate
end Arche.Developments.HomsIsomorphismTheoremsSecondAndThird.Check07

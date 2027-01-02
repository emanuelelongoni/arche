import Arche.Drills.Items.TwentyEightGroups
import Mathlib


namespace Arche.Lessons.Astra.ClassificationListUpTo1.Shared

open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ Subgroup

def M : Fin 28 → GrpCat :=
  ![GrpCat.of (C 1),
    GrpCat.of (C 2),
    GrpCat.of (C 3),
    GrpCat.of (C 4),
    GrpCat.of (C 2 × C 2),
    GrpCat.of (C 5),
    GrpCat.of (C 6),
    GrpCat.of (Equiv.Perm (Fin 3)),
    GrpCat.of (C 7),
    GrpCat.of (C 8),
    GrpCat.of (C 4 × C 2),
    GrpCat.of (Triples),
    GrpCat.of (DihedralGroup 4),
    GrpCat.of (QuaternionGroup 2),
    GrpCat.of (C 9),
    GrpCat.of (C 3 × C 3),
    GrpCat.of (C 10),
    GrpCat.of (DihedralGroup 5),
    GrpCat.of (C 11),
    GrpCat.of (C 12),
    GrpCat.of (C 6 × C 2),
    GrpCat.of (A4),
    GrpCat.of (DihedralGroup 6),
    GrpCat.of (QuaternionGroup 3),
    GrpCat.of (C 13),
    GrpCat.of (C 14),
    GrpCat.of (DihedralGroup 7),
    GrpCat.of (C 15)]

def size : Fin 28 → ℕ := ![1,2,3,4,4,5,6,6,7,8,8,8,8,8,9,9,10,10,11,12,12,12,12,12,13,14,14,15]

lemma card (i : Fin 28) : Nat.card (M i) = size i := by
  fin_cases i
  · change Nat.card (C 1) = 1
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 2) = 2
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 3) = 3
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 4) = 4
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 2 × C 2) = 4
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 5) = 5
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 6) = 6
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (Equiv.Perm (Fin 3)) = 6
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 7) = 7
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 8) = 8
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 4 × C 2) = 8
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (Triples) = 8
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (DihedralGroup 4) = 8
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (QuaternionGroup 2) = 8
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 9) = 9
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 3 × C 3) = 9
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 10) = 10
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (DihedralGroup 5) = 10
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 11) = 11
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 12) = 12
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 6 × C 2) = 12
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (A4) = 12
    exact subgroups_kept_in_place.1.1
  · change Nat.card (DihedralGroup 6) = 12
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (QuaternionGroup 3) = 12
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 13) = 13
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 14) = 14
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (DihedralGroup 7) = 14
    rw [Nat.card_eq_fintype_card]; decide +kernel
  · change Nat.card (C 15) = 15
    rw [Nat.card_eq_fintype_card]; decide +kernel

instance (i : Fin 28) : Finite (M i) :=
  Nat.finite_of_card_ne_zero (by rw [card];exact (by decide : ∀ i, size i ≠ 0) i)


end Arche.Lessons.Astra.ClassificationListUpTo1.Shared

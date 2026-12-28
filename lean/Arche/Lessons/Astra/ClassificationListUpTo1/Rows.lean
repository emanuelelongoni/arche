import Arche.Lessons.Astra.ClassificationListUpTo1.Shared
import Arche.Lessons.Astra.ZooPlan1.Statistics


namespace Arche.Lessons.Astra.ClassificationListUpTo1.Rows

open Arche.Drills.Items TwentyAndTwentyEight TwentyEightGroups TwoRunsPSquaredQ Subgroup
open Shared Arche.Lessons.Astra.ZooPlan1.Statistics

def peak : Fin 28 → ℕ := ![1,2,3,4,2,5,6,3,7,8,4,2,4,4,9,3,10,5,11,12,6,3,6,6,13,14,7,15]
def two : Fin 28 → ℕ := ![0,1,0,1,3,0,1,3,0,1,3,7,5,1,0,0,1,5,0,1,3,3,7,1,0,1,7,0]

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

lemma data (i : Fin 28) : row (M i) = (peak i,two i) := by
  fin_cases i
  · change row (C 1) = (1,0)
    apply tabulate (order_cyclic 1) <;> decide +kernel
  · change row (C 2) = (2,1)
    apply tabulate (order_cyclic 2) <;> decide +kernel
  · change row (C 3) = (3,0)
    apply tabulate (order_cyclic 3) <;> decide +kernel
  · change row (C 4) = (4,1)
    apply tabulate (order_cyclic 4) <;> decide +kernel
  · change row (C 2 × C 2) = (2,3)
    apply tabulate (order_pair 2 2) <;> decide +kernel
  · change row (C 5) = (5,0)
    apply tabulate (order_cyclic 5) <;> decide +kernel
  · change row (C 6) = (6,1)
    apply tabulate (order_cyclic 6) <;> decide +kernel
  · change row (Equiv.Perm (Fin 3)) = (3,3)
    apply tabulate (fun x : Equiv.Perm (Fin 3) => (Equiv.Perm.lcm_cycleType x).symm) <;> decide +kernel
  · change row (C 7) = (7,0)
    apply tabulate (order_cyclic 7) <;> decide +kernel
  · change row (C 8) = (8,1)
    exact r8_0
  · change row (C 4 × C 2) = (4,3)
    exact r8_1
  · change row (Triples) = (2,7)
    exact r8_2
  · change row (DihedralGroup 4) = (4,5)
    exact r8_3
  · change row (QuaternionGroup 2) = (4,1)
    exact r8_4
  · change row (C 9) = (9,0)
    apply tabulate (order_cyclic 9) <;> decide +kernel
  · change row (C 3 × C 3) = (3,0)
    apply tabulate (order_pair 3 3) <;> decide +kernel
  · change row (C 10) = (10,1)
    apply tabulate (order_cyclic 10) <;> decide +kernel
  · change row (DihedralGroup 5) = (5,5)
    apply tabulate (order_dihedral 5) <;> decide +kernel
  · change row (C 11) = (11,0)
    apply tabulate (order_cyclic 11) <;> decide +kernel
  · change row (C 12) = (12,1)
    exact r12_0
  · change row (C 6 × C 2) = (6,3)
    exact r12_1
  · change row (A4) = (3,3)
    exact r12_4
  · change row (DihedralGroup 6) = (6,7)
    exact r12_2
  · change row (QuaternionGroup 3) = (6,1)
    exact r12_3
  · change row (C 13) = (13,0)
    apply tabulate (order_cyclic 13) <;> decide +kernel
  · change row (C 14) = (14,1)
    apply tabulate (order_cyclic 14) <;> decide +kernel
  · change row (DihedralGroup 7) = (7,7)
    apply tabulate (order_dihedral 7) <;> decide +kernel
  · change row (C 15) = (15,0)
    apply tabulate (order_cyclic 15) <;> decide +kernel

lemma distinguish {i j : Fin 28} (n : Nat.card (M i) = Nat.card (M j))
    (eq : row (M i) = row (M j)) : i = j := by
  rw [card,card] at n
  rw [data,data] at eq
  have check : ∀ i j, size i = size j → (peak i,two i) = (peak j,two j) → i = j := by decide +kernel
  exact check i j n eq

theorem certificate (i j : Fin 28) (ne : i ≠ j) (n : Nat.card (M i) = Nat.card (M j)) :
    ∃ k, count (M i) k ≠ count (M j) k := by
  by_contra! h
  exact ne (distinguish n (compareRows h))

end Arche.Lessons.Astra.ClassificationListUpTo1.Rows

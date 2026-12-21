import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Quaternion

namespace Arche.Developments.ProductsDirectNormalComplement.Check04

abbrev S := Equiv.Perm (Fin 3)
abbrev t : S := Equiv.swap 0 1
abbrev c : S := finRotate 3
def H : Finset S := {1, t}
def A : Finset S := {1, c, c⁻¹}

variable {G : Type} [Group G] [DecidableEq G]

def sub (B : Finset G) := (1 : G) ∈ B ∧ ∀ x ∈ B, ∀ y ∈ B, x*y ∈ B ∧ x⁻¹ ∈ B
def norm (B : Finset G) := ∀ g : G, ∀ x ∈ B, g*x*g⁻¹ ∈ B
def comp (N K : Finset G) :=
  (∀ x ∈ K, x ∈ N → x = 1) ∧ (∀ g : G, ∃ k ∈ K, g*k⁻¹ ∈ N)

def row (N K : Finset G) (i : ℕ) :=
  sub N ∧ norm N ∧ sub K ∧
  ((comp N K ∧ norm K) ↔ i = 0) ∧
  ((comp N K ∧ ¬norm K) ↔ i = 1) ∧ (¬comp N K ↔ i = 2)

open DihedralGroup QuaternionGroup
open Multiplicative

set_option maxHeartbeats 4000000 in
theorem certificate :
    row (G := Multiplicative (ZMod 6)) {ofAdd 0, ofAdd 3} {ofAdd 0, ofAdd 2, ofAdd 4} 0 ∧
    row A H 1 ∧
    row (G := DihedralGroup 6) {r 0,r 2,r 4,sr 0,sr 2,sr 4} {r 0,r 3} 0 ∧
    row (G := DihedralGroup 4) {r 0,r 1,r 2,r 3} {r 0,sr 0} 1 ∧
    row (G := Multiplicative (ZMod 4)) {ofAdd 0,ofAdd 2} {ofAdd 0,ofAdd 2} 2 ∧
    row (G := QuaternionGroup 2) {a 0,a 1,a 2,a 3} {a 0,a 2} 2 ∧
    row (G := DihedralGroup 6) {r 0,r 1,r 2,r 3,r 4,r 5} {r 0,sr 0} 1 := by
  unfold row sub norm comp
  repeat' apply And.intro
  all_goals decide

#print axioms certificate
end Arche.Developments.ProductsDirectNormalComplement.Check04

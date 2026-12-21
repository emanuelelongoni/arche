import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.Fin.Basic

namespace Arche.Developments.ActionsCauchyRotatingTuples.Check01

abbrev C (n : ℕ) := Multiplicative (Fin n)
abbrev V := C 2 × C 2

def roots (G : Type) [Group G] [Fintype G] [DecidableEq G] (p : ℕ) :=
  Finset.univ.filter fun x : G => x ^ p = 1

open Multiplicative in
theorem certificate :
    roots (C 6) 2 = {1, ofAdd 3} ∧ (roots (C 6) 2).card = 2 ∧
    roots (C 6) 3 = {1, ofAdd 2, ofAdd 4} ∧ (roots (C 6) 3).card = 3 ∧
    roots (C 4) 2 = {1, ofAdd 2} ∧ (roots (C 4) 2).card = 2 ∧
    roots V 2 = Finset.univ ∧ (roots V 2).card = 4 := by decide

#print axioms certificate

end Arche.Developments.ActionsCauchyRotatingTuples.Check01

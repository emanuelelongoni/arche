import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Concrete

namespace Arche.Developments.SylowConjugacyConjugateAndCounted.Check08

open Equiv
abbrev G := Perm (Fin 4)
def r : G := c[0,1,2]
def S : List G := [1,r,r⁻¹]
def Q : Fin 4 → List G := fun i =>
  let t : G := ![c[1,2,3], c[0,2,3], c[0,1,3], r] i
  [1,t,t⁻¹]
def points : List (Fin 4) := [0,1,2,3]
-- Enumerate S₄ using the three square cosets.
def perms : List G :=
  let a : G := swap 0 1
  let b : G := swap 1 2
  let d : G := c[0,1,2,3]
  let square : List G := [1,d,d*d,d⁻¹,swap 0 2, swap 1 3,a*swap 2 3,b*swap 0 3]
  [1,a,b].flatMap fun g => square.map (g * ·)

-- Under the given identification i ↦ Qᵢ the action is evaluation.
def orbits := (points.map fun i => (S.map fun g => g i).toFinset).dedup

set_option maxHeartbeats 4000000 in
theorem certificate :
    perms.length = 24 ∧ perms.Nodup ∧
    (perms.filter fun g => g ≠ 1 ∧ g*g*g = 1).toFinset =
      (points.flatMap fun i => (Q i).tail).toFinset ∧
    (points.all fun i => (Q i).toFinset.card == 3) = true ∧
    (points.map fun i => (Q i).toFinset).Nodup ∧
    (S.all fun g => points.all fun i =>
      ((Q i).map fun h => g*h*g⁻¹).toFinset == (Q (g i)).toFinset) = true ∧
    (points.filter fun i => S.all fun g => g i == i) = [3] ∧
    orbits.length = 2 ∧ (orbits.map Finset.card).max? = some 3 ∧
    points.length % 3 = 1 := by decide
#print axioms certificate
end Arche.Developments.SylowConjugacyConjugateAndCounted.Check08

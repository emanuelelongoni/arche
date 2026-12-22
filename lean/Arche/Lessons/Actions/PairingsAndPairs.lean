import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm

namespace Arche.Lessons.Actions.PairingsAndPairs
open MulAction
open scoped Classical

abbrev S := Equiv.Perm (Fin 4)
abbrev Pair := Finset (Fin 4)
def A : Pair := {0,1}
def B : Finset Pair := {A,{2,3}}
def move (s : S) (p : Pair) := p.image s
def act (s : S) (b : Finset Pair) := b.image (move s)
def perms : Finset S := Finset.univ

open Equiv in
def preserve : Finset S := {1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3}

-- The final two products are (1 3 2 4) and (1 4 2 3) in one-based labels.
open Equiv in
def exchange : Finset S :=
  {swap 0 2 * swap 1 3, swap 0 3 * swap 1 2,
   swap 0 2 * swap 2 1 * swap 1 3, swap 0 3 * swap 3 1 * swap 1 2}

set_option maxHeartbeats 800000 in
theorem certificate :
    perms.card = 24 ∧
    perms.image (fun s => move s A) = Finset.univ.powersetCard 2 ∧
    (perms.image (fun s => move s A)).card = 6 ∧
    (perms.filter (fun s => move s A = A)).card = 4 ∧
    perms.image (fun s => act s B) = {B,{{0,2},{1,3}},{{0,3},{1,2}}} ∧
    (perms.image (fun s => act s B)).card = 3 ∧
    (perms.filter (fun s => act s B = B)).card = 8 ∧
    perms.filter (fun s => move s A = A) = preserve ∧
    perms.filter (fun s => act s B = B) = preserve ∪ exchange ∧
    perms.filter (fun s => move s A = {2,3}) = exchange ∧
    act (Equiv.swap 1 2) B = {{0,2},{1,3}} ∧
    act (Equiv.swap 1 3) B = {{0,3},{1,2}} ∧
    ¬ 8 ∣ 4 := by decide

#print axioms certificate
end Arche.Lessons.Actions.PairingsAndPairs

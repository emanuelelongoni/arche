import Arche.Lessons.Actions.FixedPoints
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.FixedPoints MulAction

example :
    Nat.card (stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)) = 2 ∧
    orbit (stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)) (0 : Fin 3) = {0, 1} ∧
    fixedPoints (stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)) (Fin 3) = {2} :=
  protect

example : 2 ∣ Nat.card (Equiv.Perm (Fin 3)) ∧ ¬2 ∣ Nat.card (Fin 3) ∧
    fixedPoints (Equiv.Perm (Fin 3)) (Fin 3) = ∅ :=
  evenFailure

example :
    Nat.card (Equiv.Perm (Fin 2)) = 2 ∧ Nat.card (Fin 2) = 2 ∧
    fixedPoints (Equiv.Perm (Fin 2)) (Fin 2) = ∅ :=
  shorten

#print axioms protect
#print axioms evenFailure
#print axioms shorten

variable (P X : Type*) [Group P] [MulAction P X] [Finite P] [Finite X]
  {p n : ℕ} (hp : p.Prime) (order : Nat.card P = p^n)

include hp order in
example :
    (∀ x : X, (∃ t ≤ n, Nat.card (orbit P x) = p^t) ∧
       (1 < Nat.card (orbit P x) → p ∣ Nat.card (orbit P x))) ∧
    Nat.card (fixedPoints P X) ≡ Nat.card X [MOD p] :=
  byOrbits P X hp order

include hp order in
example :
    Nat.card X % p ≤ Nat.card (fixedPoints P X) ∧
    (¬p ∣ Nat.card X → (fixedPoints P X).Nonempty) ∧
    (p ∣ Nat.card X → (fixedPoints P X).Nonempty → p ≤ Nat.card (fixedPoints P X)) :=
  guarantees P X hp order

#print axioms byOrbits
#print axioms guarantees

variable {G : Type*} [Group G] [Finite G]

example (A : Sylow p G) (R : Sylow p G) :
    R ∈ fixedPoints A.toSubgroup (Sylow p G) ↔ A.toSubgroup ≤ Subgroup.normalizer R :=
  normalizerTest A R

include hp in
example (A : Sylow p G) :
    fixedPoints A.toSubgroup (Sylow p G) = {A} ∧ Nat.card (Sylow p G) ≡ 1 [MOD p] :=
  countSylows hp A

include hp in
example :
    Nat.card (Sylow p G) ≡ 1 [MOD p] :=
  allSylows hp

example (A B : Sylow p G) (different : A ≠ B) :
    fixedPoints G (Sylow p G) = ∅ :=
  allMoves A B different

example : ∃ A : Sylow 2 (Equiv.Perm (Fin 3)),
    A.toSubgroup = stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3) ∧
    Equiv.swap (0 : Fin 3) 2 • A ≠ A ∧
    fixedPoints A.toSubgroup (Sylow 2 (Equiv.Perm (Fin 3))) = {A} ∧
    fixedPoints (Equiv.Perm (Fin 3)) (Sylow 2 (Equiv.Perm (Fin 3))) = ∅ ∧
    Nat.card (Sylow 2 (Equiv.Perm (Fin 3))) ≡ 1 [MOD 2] :=
  seatsAgain

#print axioms release
#print axioms normalizerTest
#print axioms countSylows
#print axioms allSylows
#print axioms allMoves
#print axioms seatsAgain

include hp order in
example (positive : 0 < n) :
    p ∣ Nat.card (Subgroup.center P) ∧ p ≤ Nat.card (Subgroup.center P) ∧
    p - 1 ≤ ((Subgroup.center P : Set P) \ {1}).ncard :=
  centre P hp order positive

#print axioms centre

example (A R : Sylow p G) (s : A.toSubgroup) :
    ((s • R : Sylow p G) : Set G) = (fun r => (s : G) * r * (s : G)⁻¹) '' (R : Set G) :=
  conjugate A R s

example :
    Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
    orbit (Equiv.Perm (Fin 3)) (0 : Fin 3) = Set.univ ∧
    fixedPoints (Equiv.Perm (Fin 3)) (Fin 3) = ∅ :=
  release

example : Nat.card (orbit (Equiv.Perm (Fin 3)) (0 : Fin 3)) = 3 ∧
    3 ∣ Nat.card (Equiv.Perm (Fin 3)) :=
  oddOrbit

example (A : Sylow 2 S) (seat : A.toSubgroup = H) :
    swap13 * swap12 * swap13⁻¹ ∈ swap13 • A ∧
    (swap13 * swap12 * swap13⁻¹) (2 : Fin 3) = 1 :=
  displaced A seat

#print axioms oddOrbit
#print axioms displaced
#print axioms conjugate

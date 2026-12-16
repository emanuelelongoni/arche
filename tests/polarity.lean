import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Polarity
variable {X Y : Type*} (R : X → Y → Prop) (A A' : Set X) (B : Set Y)
example : B ⊆ cols R A ↔ A ⊆ rows R B := rectangle R A B
example : (A ⊆ rows R (cols R A)) ∧ (B ⊆ cols R (rows R B)) := bounds R A B
example : Antitone (cols R) ∧ Antitone (rows R) := reversing R

example : cols R (rows R (cols R A)) = cols R A ∧
    rows R (cols R (rows R B)) = rows R B := halfway R A B
example : (rows R (cols R A) = A ↔ ∃ C, rows R C = A) ∧
    (cols R (rows R B) = B ↔ ∃ D, cols R D = B) := images R A B
example (h : rows R (cols R A) = A) (h' : rows R (cols R A') = A') :
    A ⊆ A' ↔ cols R A' ⊆ cols R A := reflectClosed R A A' h h'
example : GaloisConnection (fun S => OrderDual.toDual (cols R S))
    (fun T => rows R (OrderDual.ofDual T)) := covariant R
open CategoryTheory
example : (covariant R).monotone_l.functor ⊣ (covariant R).monotone_u.functor :=
  toAdjunction R
#print axioms Arche.Polarity.rectangle
#print axioms bounds
#print axioms reversing
#print axioms halfway
#print axioms closures
#print axioms images
#print axioms reflectClosed
#print axioms covariant
#print axioms Arche.Polarity.interior
#print axioms toAdjunction

example : IsClosure (rows R ∘ cols R) ∧ IsClosure (cols R ∘ rows R) := closures R
example : (∀ T, left R (right R T) ≤ T) ∧ Monotone (left R ∘ right R) ∧
    (∀ T, left R (right R (left R (right R T))) = left R (right R T)) :=
  Arche.Polarity.interior R

open Key Door
example : cols opens {red} = {east} ∧ rows opens (cols opens {red}) = {master, red} ∧
    rows opens (cols opens {red}) ≠ {red} ∧
    cols opens {master, red} = {east} ∧ rows opens (cols opens {master, red}) = {master, red} :=
  lost
example (K : Set Key) (D : Set Door) :
    (rows opens (cols opens K) = K ↔ K = {master} ∨ K = {master, red} ∨
      K = {master, blue} ∨ K = {master, red, blue}) ∧ cols opens (rows opens D) = D :=
  closedLists K D
example (S : Set X) :
    cols Ne S = Sᶜ ∧ rows Ne S = Sᶜ ∧ rows Ne (cols Ne S) = S ∧ cols Ne (rows Ne S) = S :=
  books S
#print axioms lost
#print axioms chart
#print axioms closedLists
#print axioms books
example : (∀ (K : Set Key) (D : Set Door), D ⊆ cols opens K ↔ K ⊆ rows opens D) ∧
    rows opens (cols opens {red}) ≠ {red} := Arche.Polarity.counterexample
#print axioms Arche.Polarity.counterexample

example : Monotone (left R) ∧ Monotone (right R) := increasing R
example : Line {east, west} {master} ∧ Line {east} {master, red} ∧
    Line {west} {master, blue} ∧ Line ∅ {master, red, blue} := chart
example : (tripMonad R).obj A = rows R (cols R A) := rfl
example : (tripMonad R).η.app A = (toAdjunction R).unit.app A := rfl
example : (tripMonad R).μ.app A =
    (increasing R).2.functor.map ((toAdjunction R).counit.app (left R A)) := rfl
#print axioms increasing
#print axioms triangles
#print axioms tripMonad

-- The unit square uses the same component on each row set as the adjunction.
example (f : A ⟶ A') :
    f ≫ (tripMonad R).η.app A' = (tripMonad R).η.app A ≫ (tripMonad R).map f :=
  Arche.Polarity.unitNaturality R f
#print axioms Arche.Polarity.unitNaturality

-- No witness on either list is needed, even for an empty universe.
example : rows Ne (cols Ne (∅ : Set Empty)) = ∅ := (books (∅ : Set Empty)).2.2.1
example : rows Ne (cols Ne (∅ : Set X)) = ∅ := (books (∅ : Set X)).2.2.1
example : rows Ne (cols Ne (Set.univ : Set X)) = Set.univ :=
  (books (Set.univ : Set X)).2.2.1

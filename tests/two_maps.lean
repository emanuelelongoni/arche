import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Set Arche.TwoMaps
open scoped Topology

variable {X A B Z : Type*} [a : TopologicalSpace A] [b : TopologicalSpace B]
  [z : TopologicalSpace Z]

-- Ask for the actual generators and both legs before testing arbitrary machines.
example (f : X → A) (g : X → B) :
    initial f g = TopologicalSpace.generateFrom
      {W | (∃ U, IsOpen U ∧ f ⁻¹' U = W) ∨ (∃ V, IsOpen V ∧ g ⁻¹' V = W)} :=
  rfl

example (f : X → A) (g : X → B) :
    Continuous[initial f g, a] f ∧ Continuous[initial f g, b] g ∧
    ∀ t : TopologicalSpace X, Continuous[t, a] f → Continuous[t, b] g →
      ∀ W, (initial f g).IsOpen W → t.IsOpen W := least f g

example (f : X → A) (g : X → B) (h : Z → X) :
    Continuous[z, initial f g] h ↔ Continuous (f ∘ h) ∧ Continuous (g ∘ h) :=
  mapIn f g h

#print axioms least
#print axioms mapIn

example (i : A → X) (j : B → X) (W : Set X) :
    (finalSpace i j).IsOpen W ↔ IsOpen (i ⁻¹' W) ∧ IsOpen (j ⁻¹' W) := Iff.rfl

example (i : A → X) (j : B → X) :
    Continuous[a, finalSpace i j] i ∧ Continuous[b, finalSpace i j] j ∧
    ∀ t : TopologicalSpace X, Continuous[a, t] i → Continuous[b, t] j →
      ∀ W, t.IsOpen W → (finalSpace i j).IsOpen W := greatest i j

example (i : A → X) (j : B → X) (k : X → Z) :
    Continuous[finalSpace i j, z] k ↔ Continuous (k ∘ i) ∧ Continuous (k ∘ j) :=
  mapOut i j k

#print axioms greatest
#print axioms mapOut

section
local instance : TopologicalSpace Bool := Arche.Separation.oneWay
local notation "S" => Arche.Separation.oneWay

example :
    Continuous[⊥, S] (@id Bool) ∧ Continuous[⊥, S] (fun _ : Bool => false) ∧
    (∀ t : TopologicalSpace Bool, ∀ U, t.IsOpen U → IsOpen[⊥] U) ∧
    Continuous ((@id Bool) ∘ id) ∧ Continuous ((fun _ : Bool => false) ∘ id) ∧
    IsOpen[⊥] ({false} : Set Bool) ∧ id ⁻¹' ({false} : Set Bool) = {false} ∧
    ¬ IsOpen (id ⁻¹' ({false} : Set Bool)) ∧ ¬ Continuous[S, ⊥] (@id Bool) :=
  wrongChoice

example (h : Z → Bool) :
    (∀ t : TopologicalSpace Bool, Continuous[t, S] id → t.IsOpen {true}) ∧
    Continuous (@id Bool) ∧ Continuous (fun _ : Bool => false) ∧
    (Continuous h ↔ Continuous (id ∘ h) ∧ Continuous ((fun _ : Bool => false) ∘ h)) :=
  copyTest h

#print axioms wrongChoice
#print axioms copyTest

example : (@id Bool) ⁻¹' ({true} : Set Bool) = {true} ∧
    Bool.not ⁻¹' ({true} : Set Bool) = {false} := flashSets

example : initial (@id Bool) Bool.not = ⊥ := readerSpace

example (h : Z → Bool) :
    Continuous[z, ⊥] h ↔ Continuous (id ∘ h) ∧ Continuous (Bool.not ∘ h) :=
  newReaders h

example : finalSpace (@id Bool) Bool.not = ⊤ := entranceSpace

example (k : Bool → Z) :
    Continuous[⊤, z] k ↔ Continuous (k ∘ id) ∧ Continuous (k ∘ Bool.not) :=
  newEntrances k

example : (Bool.not ∘ id) ⁻¹' ({true} : Set Bool) = {false} ∧
    Continuous ((@id Bool) ∘ id) ∧ ¬ Continuous (Bool.not ∘ (@id Bool)) := caught

#print axioms flashSets
#print axioms readerSpace
#print axioms newReaders
#print axioms entranceSpace
#print axioms newEntrances
#print axioms caught
end

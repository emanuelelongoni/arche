import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Set Arche.Sierpinski
open scoped Topology

-- The encoder round trips do not need a topology or an openness premise.
example {A : Type*} (b : Bool) (U : Set A) : write b U ⁻¹' {b} = U :=
  readWrite b U

example {A : Type*} (b : Bool) (f : A → Bool) : write b (f ⁻¹' {b}) = f :=
  writeRead b f

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

example (f : X → Bool) :
    Continuous[_, Arche.Separation.oneWay] f ↔ IsOpen (f ⁻¹' {true}) :=
  test true f

example (f : X → Bool) :
    Continuous[_, reversed] f ↔ IsOpen (f ⁻¹' {false}) :=
  test false f

-- Demand both conclusions from the public certificate on the actual row.
example (b : Bool) (U : Set X) (ho : IsOpen U) :
    Continuous[_, key b] (write b U) ∧ write b U ⁻¹' {b} = U :=
  record b U ho

example (X : Type*) [TopologicalSpace X] :
    {U : Set X | IsOpen U} =
      {U | ∃ f : X → Bool, Continuous[_, Arche.Separation.oneWay] f ∧ f ⁻¹' {true} = U} :=
  restore true X

example (V : Set Bool) :
    reversed.IsOpen V ↔ V = ∅ ∨ V = {false} ∨ V = univ := opens false V

example (b : Bool) (X : Type*) [TopologicalSpace X] :
    ∃ e : {f : X → Bool // Continuous[_, key b] f} ≃ {U : Set X // IsOpen U},
      (∀ f, (e f).val = f.val ⁻¹' {b}) ∧
      (∀ U x, (e.symm U).val x = b ↔ x ∈ U.val) := classify b X

example (b : Bool) (X : Type*) [TopologicalSpace X] [IsEmpty X] :
    (∃! f : X → Bool, Continuous[_, key b] f) ∧ (∃! U : Set X, IsOpen U) ∧
    (∀ f : X → Bool, f ⁻¹' {b} = ∅) ∧ (∅ : Set X) = univ :=
  noSites b X

example (g : X → Bool) : Continuous[_, reversed] g → IsClosed (g ⁻¹' {true}) :=
  wrongFibre g

example :
    Continuous[Arche.Separation.oneWay, reversed] Bool.not ∧
    Bool.not ⁻¹' {false} = {true} ∧ Bool.not ⁻¹' {true} = {false} ∧
    ¬ Arche.Separation.oneWay.IsOpen (Bool.not ⁻¹' {true}) :=
  wrongKey

example (h : X → Y) (U : Set Y) :
    (write true U ∘ h) ⁻¹' {true} = h ⁻¹' U := copyOnes h U

example (h : X → Y) : Continuous h ↔
    ∀ f : Y → Bool, Continuous[_, Arche.Separation.oneWay] f →
       Continuous[_, Arche.Separation.oneWay] (f ∘ h) := audit h

example (h : X → Y) (U : Set Y) (o : IsOpen U) (bad : ¬ IsOpen (h ⁻¹' U)) :
    Continuous[_, Arche.Separation.oneWay] (write true U) ∧
    ¬ Continuous[_, Arche.Separation.oneWay] (write true U ∘ h) := catchRow h U o bad

section
local instance : TopologicalSpace Bool := Arche.Separation.oneWay
example (a : Z → C(X, Bool)) :
    Continuous[_, Arche.MapFamily.pointwise X Bool] a ↔
      ∀ x : X, IsOpen {z | a z x = true} := columns a
end

#print axioms opens
#print axioms test
#print axioms readWrite
#print axioms writeRead
#print axioms record
#print axioms classify
#print axioms restore
#print axioms noSites
#print axioms wrongFibre
#print axioms wrongKey
#print axioms copyOnes
#print axioms audit
#print axioms catchRow
#print axioms columns

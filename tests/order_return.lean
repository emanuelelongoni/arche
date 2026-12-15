import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.OrderTransport

example {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P → Q)
    (test : ∀ x y, x ≤ y ↔ f x ≤ f y) : Function.Surjective f ↔ Function.Bijective f :=
  embedding f test

example (x y : Bits) : bag x ⊆ bag y ↔ code x ∣ code y :=
  (membership x y).trans (table.2.2.1 x y)

variable {P Q ι : Type*} [Lattice P] [Lattice Q]

example (f : P ≃o Q) (a b : P) :
    f (a ⊔ b) = f a ⊔ f b ∧ f (a ⊓ b) = f a ⊓ f b := pair f a b

-- The two assertions have separate existence conditions. No inhabited index
-- type, finite family or completeness is assumed.
example (f : P → Q) (onto : Function.Surjective f)
    (rev : ∀ x y, x ≤ y ↔ f y ≤ f x) (a : ι → P) :
    (∀ m, IsGLB (Set.range a) m → IsLUB (Set.range (f ∘ a)) (f m)) ∧
    (∀ j, IsLUB (Set.range a) j → IsGLB (Set.range (f ∘ a)) (f j)) :=
  reverseFamily f onto rev a

example (f : P → Q) (g : Q → P) (r : Function.RightInverse g f)
    (rev : ∀ x y, x ≤ y ↔ f y ≤ f x) (a : ι → P) {m : P} {j : Q}
    (hm : IsGLB (Set.range a) m) (hj : IsLUB (Set.range (f ∘ a)) j) :
    f m = j := printed f g r rev a hm hj

example : (∀ x y, x ≤ y ↔ extra y ≤ extra x) ∧ ¬ Function.Surjective extra ∧
    extra (left ⊓ right) ≠ extra left ⊔ extra right ∧
    extra (left ⊔ right) ≠ extra left ⊓ extra right := extraBits

example : Function.Bijective flipBits ∧ (∀ x y, x ≤ y ↔ flipBits y ≤ flipBits x) ∧
    flipBits (left ⊔ right) ≠ flipBits left ⊔ flipBits right := flipTest

example {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (H K : Set.Ici N) :
    (H ⊔ K : Set.Ici N).val.map (QuotientGroup.mk' N) =
      H.val.map (QuotientGroup.mk' N) ⊔ K.val.map (QuotientGroup.mk' N) ∧
    (H ⊓ K : Set.Ici N).val.map (QuotientGroup.mk' N) =
      H.val.map (QuotientGroup.mk' N) ⊓ K.val.map (QuotientGroup.mk' N) :=
  quotient N H K

example {k E : Type*} [Field k] [Field E] [Algebra k E] [FiniteDimensional k E] [IsGalois k E]
    (K L : IntermediateField k E) :
    (K ⊓ L).fixingSubgroup = K.fixingSubgroup ⊔ L.fixingSubgroup ∧
    (K ⊔ L).fixingSubgroup = K.fixingSubgroup ⊓ L.fixingSubgroup := fields K L

#print axioms Arche.OrderTransport.embedding
#print axioms Arche.OrderTransport.pair
#print axioms Arche.OrderTransport.reverseFamily
#print axioms Arche.OrderTransport.printed
#print axioms Arche.OrderTransport.quotient
#print axioms Arche.OrderTransport.fields
#print axioms Arche.OrderTransport.membership
#print axioms Arche.OrderTransport.table
#print axioms Arche.OrderTransport.flipTest
#print axioms Arche.OrderTransport.extraBits

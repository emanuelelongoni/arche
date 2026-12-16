import Arche

open Arche.RoundTrips
open scoped Topology

-- Plain functions and just the product rule. No packaged inverse or unit hypothesis.
example {G H : Type*} [Group G] [Group H] (f : G → H)
    (mul : ∀ a b, f (a * b) = f a * f b) :
    Function.Bijective f ↔ ∃ r : H → G, (∀ x y, r (x * y) = r x * r y) ∧
      r ∘ f = id ∧ f ∘ r = id :=
  reversible f mul

#print axioms Arche.RoundTrips.reversible

-- The notation is right to left. Endpoints of the chain vary independently.
example {G H K : Type*} [Group G] [Group H] [Group K] (f : G → H) (g : H → K)
    (F : ∀ a b, f (a * b) = f a * f b) (D : ∀ a b, g (a * b) = g a * g b) :
    ∀ a b, (g ∘ f) (a * b) = (g ∘ f) a * (g ∘ f) b :=
  composite f g F D

example {G H K L : Type*} (f : G → H) (g : H → K) (h : K → L) :
    h ∘ (g ∘ f) = (h ∘ g) ∘ f := regroup f g h

example {G H : Type*} [Group G] (f : G → H) :
    (∀ a b : G, id (a * b) = id a * id b) ∧ f ∘ id = f ∧ id ∘ f = f :=
  idle f

-- These are the two operations as given to the reader.
example : (∀ a b, write (a + b) = write a + write b) ∧
    (∀ p q, readSlip (p + q) = readSlip p + readSlip q) ∧
    write 4 = (4, 8) ∧ readSlip (4, 8) = 4 ∧ readSlip ∘ write = id ∧
    readSlip (4, 7) = 3 ∧ write 3 = (3, 6) ∧ write ∘ readSlip ≠ id :=
  slips

#print axioms Arche.RoundTrips.composite
#print axioms Arche.RoundTrips.regroup
#print axioms Arche.RoundTrips.idle
#print axioms Arche.RoundTrips.slips

example : Function.Bijective (fun n : ℤ => n + 1) ∧
    ¬ (∀ a b : ℤ, (a + b) + 1 = (a + 1) + (b + 1)) := shift

example : Function.Bijective (@id Bool) ∧ Continuous[⊥, ⊤] (@id Bool) ∧
    ¬ (∃ r : Bool → Bool, Continuous[⊤, ⊥] r ∧ r ∘ id = id ∧ id ∘ r = id) :=
  spaces

example : (∀ p q, keep (p + q) = keep p + keep q) ∧
    (∀ p q, restore (p + q) = restore p + restore q) ∧
    restore ∘ keep = id ∧ keep ∘ restore = id ∧
    keep (4, 7) = (4, 3) ∧ keep (3, 6) = (3, 3) ∧ keep (4, 7) ≠ keep (3, 6) :=
  repair

#print axioms Arche.RoundTrips.inverseRule
#print axioms Arche.RoundTrips.shift
#print axioms Arche.RoundTrips.spaces
#print axioms Arche.RoundTrips.repair

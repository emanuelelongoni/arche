import Arche

open Arche.Witt

example :
    (0 : ZMod 1) = 1 ∧
    (∀ x : ZMod 1, x = 0) ∧
    (∀ x : ZMod 1, x ≠ 0 → IsUnit x) ∧
    IsUnit (0 : ZMod 1) ∧
    (∀ x y : ZMod 1, x * y = y * x) ∧
    (∀ x : Subring.center (ZMod 1), x = 0) ∧
    ¬ IsField (Subring.center (ZMod 1)) :=
  zeroRing

example {R : Type*} [Ring R] (hne : (0 : R) ≠ 1)
    (inv : ∀ x : R, x ≠ 0 → IsUnit x) (x : R) : IsUnit x ↔ x ≠ 0 :=
  unitsIff hne inv x

/-- info: 'Arche.Witt.zeroRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Witt.zeroRing

/-- info: 'Arche.Witt.unitsIff' does not depend on any axioms -/
#guard_msgs in
#print axioms Arche.Witt.unitsIff

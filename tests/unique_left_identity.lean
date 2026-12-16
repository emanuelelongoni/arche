import Arche

-- No unit, commutativity, nontriviality or finiteness hypothesis.
example {R : Type*} [NonUnitalRing R] (e : R)
    (left : ∀ a : R, e * a = a)
    (unique : ∀ u : R, (∀ a : R, u * a = a) → u = e) :
    ∀ b : R, e * b = b ∧ b * e = b :=
  Arche.LeftIdentity.twoSided e left unique

-- The correction takes the printed order of terms.
example {R : Type*} [NonUnitalRing R] (e : R)
    (left : ∀ a : R, e * a = a)
    (unique : ∀ u : R, (∀ a : R, u * a = a) → u = e) :
    ∀ b : R, e * b = b ∧ b * e = b :=
  Arche.LeftIdentity.repair e left unique

example :
    (∀ a : ℤ, (1 : ℤ) * a = a) ∧
    (∀ u : ℤ, (∀ a : ℤ, u * a = a) → u = 1) ∧
    ((0 : ℤ) * 1 - 0 - 1) * 1 = -1 ∧ ((0 : ℤ) * 1 - 0 - 1) * 1 ≠ 1 :=
  Arche.LeftIdentity.integerTest

example :
    (∀ a : ZMod 2, (1 : ZMod 2) * a = a) ∧
    (∀ u : ZMod 2, (∀ a : ZMod 2, u * a = a) → u = 1) ∧
    (0 : ZMod 2) * 1 - 0 - 1 = 1 ∧
    (∀ a : ZMod 2, (0 * 1 - 0 - 1) * a = a) ∧
    (0 : ZMod 2) * 1 = 0 ∧ (0 : ZMod 2) * 1 ≠ 1 :=
  Arche.LeftIdentity.parityTest

/-- info: 'Arche.LeftIdentity.twoSided' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Arche.LeftIdentity.twoSided

/-- info: 'Arche.LeftIdentity.repair' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Arche.LeftIdentity.repair

/-- info: 'Arche.LeftIdentity.fixesOne' does not depend on any axioms -/
#guard_msgs in
#print axioms Arche.LeftIdentity.fixesOne

/-- info: 'Arche.LeftIdentity.integerTest' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Arche.LeftIdentity.integerTest

/-- info: 'Arche.LeftIdentity.parityTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.LeftIdentity.parityTest

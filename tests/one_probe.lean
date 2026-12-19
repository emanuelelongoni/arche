import Arche

open Arche.OneProbe Arche.Lessons.Products.DirectProduct

section
variable {P X Y S : Type*}

example (p : P → X) (q : P → Y)
    (test : ∀ (a : Unit → X) (b : Unit → Y), ∃! u : Unit → P, p ∘ u = a ∧ q ∘ u = b)
    (a : S → X) (b : S → Y) : ∃! u : S → P, p ∘ u = a ∧ q ∘ u = b :=
  singletonTest p q test a b
end

example {P G H : Type*} [Group P] [Group G] [Group H] (p : P →* G) (q : P →* H) :
    Test PointGroup p q := pointTest p q

example :
    Test PointGroup toBits toBits ∧
    (¬ ∃ f : BitGroup →* PointGroup, toBits.comp f = MonoidHom.id BitGroup ∧ toBits.comp f = 1) ∧
    (¬ ∃ f : Multiplicative ℤ →* PointGroup, toBits.comp f = parity ∧ toBits.comp f = 1) ∧
    ¬ HasProductProperty toBits toBits := missedRow

example {S : Type*} [Group S] : ∃! _ : S →* PointGroup, True := terminal S

section
variable {P G H S : Type*} [Group P] [Group G] [Group H] [Group S]

example : Function.Bijective (fun f : Multiplicative ℤ →* P => f (Multiplicative.ofAdd 1)) :=
  (evaluation P).bijective
example (x : G) (n : ℤ) :
    (evaluation G).symm x (Multiplicative.ofAdd n) = x ^ n := rfl
end

section
variable {P G H S : Type*} [Group P] [Group G] [Group H] [Group S]
variable (p : P →* G) (q : P →* H)
  (test : ∀ (a : Multiplicative ℤ →* G) (b : Multiplicative ℤ →* H),
    ∃! u : Multiplicative ℤ →* P, p.comp u = a ∧ q.comp u = b)

example : Test Integers p q ↔ ∀ z : G × H, ∃! x : P, (p x, q x) = z :=
  entries p q

include test in
example : ∃ r : G × H →* P, (∀ x, r (p x, q x) = x) ∧ (∀ z, (p (r z), q (r z)) = z) :=
  inverseMap p q test

include test in
example (a : S →* G) (b : S →* H) :
    ∃! u : S →* P, p.comp u = a ∧ q.comp u = b := allSources p q test S a b

example : (∀ (K : Type) [Group K], Test K p q) ↔ Test (Multiplicative ℤ) p q :=
  oneSourceIff p q
end

example (A : Type*) [CommGroup A] (x y : A) : mix A (x, y) = x * y := rfl

example (A S : Type*) [CommGroup A] [Group S] :
    Test S (MonoidHom.fst A A) (mix A) := mixedReadings A S

-- The old exercise uses the kernel, then the integers, without building an inverse.
example {P G H : Type} [Group P] [Group G] [Group H]
    (p : P →* G) (q : P →* H) (h : HasProductProperty p q) :
    Function.Bijective (fun x => (p x, q x)) :=
  directExerciseProductMapByKernelAndIntegers p q h

/-- info: 'Arche.OneProbe.singletonTest' depends on axioms: [Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.OneProbe.singletonTest
/-- info: 'Arche.OneProbe.terminal' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Arche.OneProbe.terminal
/-- info: 'Arche.OneProbe.point' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Arche.OneProbe.point
/-- info: 'Arche.OneProbe.pointTest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Arche.OneProbe.pointTest
/-- info: 'Arche.OneProbe.missedRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.OneProbe.missedRow
/-- info: 'Arche.OneProbe.evaluation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Arche.OneProbe.evaluation
/-- info: 'Arche.OneProbe.entries' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Arche.OneProbe.entries
/-- info: 'Arche.OneProbe.inverseMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.OneProbe.inverseMap
/-- info: 'Arche.OneProbe.allSources' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.OneProbe.allSources
/-- info: 'Arche.OneProbe.oneSourceIff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.OneProbe.oneSourceIff
/-- info: 'Arche.OneProbe.mixedReadings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.OneProbe.mixedReadings
/-- info: 'Arche.Lessons.Products.DirectProduct.directExerciseProductMapByKernelAndIntegers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Arche.Lessons.Products.DirectProduct.directExerciseProductMapByKernelAndIntegers
/-- info: 'Arche.Lessons.Products.DirectProduct.pairHomUnique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Arche.Lessons.Products.DirectProduct.pairHomUnique

universe u

example {P G H : Type u} [Group P] [Group G] [Group H]
    [Subsingleton P] (p : P →* G) (q : P →* H) :
    (Nontrivial G → ¬ ∃ f : G →* P, p.comp f = MonoidHom.id G ∧ q.comp f = 1) ∧
    (Nontrivial H → ¬ ∃ f : H →* P, p.comp f = 1 ∧ q.comp f = MonoidHom.id H) ∧
    (HasProductProperty p q ↔ Subsingleton G ∧ Subsingleton H) := trivialCandidate p q

/-- info: 'Arche.OneProbe.trivialCandidate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.OneProbe.trivialCandidate

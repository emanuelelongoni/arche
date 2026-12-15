import Arche

open Set
open Arche.MapFamily
open scoped Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

example [WeaklyLocallyCompactSpace X] [T2Space X]
    (x : X) (f : C(X, Y)) (U : Set Y) (h : IsOpen U) (hx : f x ∈ U) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ f ⁻¹' U ∧
      IsOpen (V ×ˢ {g : C(X, Y) | MapsTo g (closure V) U}) ∧
      (x, f) ∈ V ×ˢ {g : C(X, Y) | MapsTo g (closure V) U} ∧
      MapsTo (fun p : X × C(X, Y) => p.2 p.1)
        (V ×ˢ {g : C(X, Y) | MapsTo g (closure V) U}) U :=
  rectangle x f U h hx

example [WeaklyLocallyCompactSpace X] [T2Space X] :
    Continuous (fun p : X × C(X, Y) => p.2 p.1) :=
  evaluate

example :
    letI : TopologicalSpace C(ℝ, ℝ) :=
      TopologicalSpace.induced (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) inferInstance
    ¬ ContinuousAt (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2) (sensor 0, 0) :=
  pointwiseFails

example (g : C(X × Z, Y)) : Continuous (rows g) :=
  split g

example [WeaklyLocallyCompactSpace X] [T2Space X] (a : Z → C(X, Y)) (h : Continuous a) :
    Continuous (fun p : X × Z => a p.2 p.1) :=
  joinFamily h

example : Continuous (fun t : ℝ => shift t) ∧
    Continuous (fun p : ℝ × ℝ => shift p.2 p.1) ∧
    (∀ t : ℝ, shift t t = 2 * t) ∧ Continuous (fun t : ℝ => shift t t) :=
  returnToSensor

example [WeaklyLocallyCompactSpace X] [T2Space X] :
    Continuous (fun p : C(X, Y) × X => p.1 p.2) :=
  functionFirst

example [T2Space X] : True := by
  fail_if_success have _ : Continuous (fun p : X × C(X, Y) => p.2 p.1) := evaluate
  trivial

example [WeaklyLocallyCompactSpace X] : True := by
  fail_if_success have _ : Continuous (fun p : X × C(X, Y) => p.2 p.1) := evaluate
  trivial

example (a : Z → C(X, Y)) :
    Continuous[_, TopologicalSpace.induced (fun f : C(X, Y) => (f : X → Y)) inferInstance] a ↔
      ∀ x : X, Continuous (fun z => a z x) := pointTest a

example (x t : ℝ) : sensor t x = 2*t*x / (t^2 + x^2) := rfl
example : sensor 0 0 = 0 := atOrigin
example (t : ℝ) (h : t ≠ 0) : sensor t t = 1 := moving h
example (x t : ℝ) : shift t x = x + t := rfl

example (g : C(X × Z, Y)) (z : Z) (x : X) : rows g z x = g (x,z) := rfl

example (b : ℝ → C(ℝ, ℝ)) (h : ¬ ContinuousAt (fun t => b t t) 0) :
    ¬ ContinuousAt b 0 := detectJump b h

example : ¬ IsOpen ({0} : Set ℝ) ∧
    Continuous[_, TopologicalSpace.induced (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) inferInstance] sensor ∧
    ¬ ContinuousAt (fun t : ℝ => sensor t t) 0 ∧
    (letI : TopologicalSpace C(ℝ, ℝ) :=
      TopologicalSpace.induced (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) inferInstance
     ¬ ContinuousAt (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2) (sensor 0, 0) ∧
     ¬ Continuous (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2)) :=
  pointwiseAnswer

example : Continuous shift ∧
    Continuous (fun p : ℝ × ℝ => shift p.2 p.1) ∧
    (∀ t : ℝ, shift t t = 2 * t) ∧ Continuous (fun t : ℝ => shift t t) ∧
    (∀ b : ℝ → C(ℝ, ℝ), ¬ ContinuousAt (fun t => b t t) 0 → ¬ ContinuousAt b 0) ∧
    ¬ ContinuousAt sensor 0 :=
  transfer

example : IsCompact ({0} : Set ℝ) ∧ ({0} : Set ℝ) ∉ 𝓝 (0 : ℝ) :=
  singletonTest

/-- info: 'Arche.MapFamily.evaluate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.MapFamily.evaluate

/-- info: 'Arche.MapFamily.functionFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.MapFamily.functionFirst

/-- info: 'Arche.MapFamily.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.MapFamily.split

/-- info: 'Arche.MapFamily.joinFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.MapFamily.joinFamily

/-- info: 'Arche.MapFamily.pointTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.MapFamily.pointTest

/-- info: 'Arche.MapFamily.pointwiseFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.MapFamily.pointwiseFails

/-- info: 'Arche.MapFamily.returnToSensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.MapFamily.returnToSensor

/-- info: 'Arche.MapFamily.detectJump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.MapFamily.detectJump

/-- info: 'Arche.MapFamily.pointwiseAnswer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.MapFamily.pointwiseAnswer

/-- info: 'Arche.MapFamily.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.MapFamily.transfer

/-- info: 'Arche.MapFamily.singletonTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.MapFamily.singletonTest

/-- info: 'Arche.MapFamily.rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.MapFamily.rectangle

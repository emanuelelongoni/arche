import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.MapFamily Arche.FunctionSpace

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
variable {Z W D : Type*} [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace D]

example (τ : TopologicalSpace C(X, Y)) :
    letI : TopologicalSpace C(X, Y) := τ
    (∀ (P : Type (max u v)) [TopologicalSpace P] (a : P → C(X, Y)), Continuous a →
      Continuous (fun p : X × P => a p.2 p.1)) ↔
      Continuous (fun p : X × C(X, Y) => p.2 p.1) :=
  identityTest τ

example (τ : TopologicalSpace C(X, Y)) :
    letI : TopologicalSpace C(X, Y) := τ
    Continuous (fun p : X × C(X, Y) => p.2 p.1) →
    ∀ a : Z → C(X, Y), Continuous a → Continuous (fun p : X × Z => a p.2 p.1) :=
  feedFamily τ

example :
    letI : TopologicalSpace C(ℝ, ℝ) :=
      TopologicalSpace.induced (fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) inferInstance
    Continuous (id : C(ℝ, ℝ) → C(ℝ, ℝ)) ∧
      ¬ Continuous (fun p : ℝ × C(ℝ, ℝ) => p.2 p.1) :=
  pointwiseIdentity

example (g : C(X × Z, Y)) (z : Z) (x : X) : takeRows g z x = g (x,z) := rfl
example (g : C(X × Z, Y)) : Continuous (takeRows g) := (takeRows g).continuous

section
variable [WeaklyLocallyCompactSpace X] [T2Space X]

example (a : C(Z, C(X, Y))) (x : X) (z : Z) : readRows a (x,z) = a z x := rfl

example (g : C(X × Z, Y)) (a : C(Z, C(X, Y))) :
    readRows (takeRows g) = g ∧ takeRows (readRows a) = a ∧
    Function.Bijective (takeRows : C(X × Z, Y) → C(Z, C(X, Y))) :=
  inverseTrips g a
end

variable {A : Type*} [TopologicalSpace A]

example (u : C(W, Z)) (x : X) (w : W) : leftMap X u (x, w) = (x, u w) := rfl
example (u : C(W, Z)) (u' : C(Z, A)) :
    leftMap X (ContinuousMap.id W) = ContinuousMap.id (X × W) ∧
    leftMap X (u'.comp u) = (leftMap X u').comp (leftMap X u) :=
  leftLaws X u u'

section
variable [WeaklyLocallyCompactSpace X] [T2Space X]

example (v : C(Y, D)) (f : C(X, Y)) (x : X) : rightMap X v f x = v (f x) := rfl
example (v : C(Y, D)) (v' : C(D, A)) :
    rightMap X (ContinuousMap.id Y) = ContinuousMap.id C(X, Y) ∧
    rightMap X (v'.comp v) = (rightMap X v').comp (rightMap X v) :=
  rightLaws X v v'

example (u : C(W, Z)) (g : C(X × Z, Y)) (v : C(Y, D)) :
    takeRows (v.comp (g.comp (leftMap X u))) =
      (rightMap X v).comp ((takeRows g).comp u) :=
  naturality u g v
end

-- Both the shrinking invocation and the log now lose a required input.
example [T2Space X] (g : C(X × Z, Y)) (_a : C(Z, C(X, Y))) (x : X) (f : C(X, Y))
    (U : Set Y) (_ho : IsOpen U) (_hx : f x ∈ U) : Continuous (rows g) := by
  fail_if_success have := rectangle x f U _ho _hx
  fail_if_success have := readRows _a
  exact Arche.MapFamily.split g

example [WeaklyLocallyCompactSpace X] (g : C(X × Z, Y)) (_a : C(Z, C(X, Y)))
    (x : X) (f : C(X, Y)) (U : Set Y) (_ho : IsOpen U) (_hx : f x ∈ U) : Continuous (rows g) := by
  fail_if_success have := rectangle x f U _ho _hx
  fail_if_success have := readRows _a
  exact Arche.MapFamily.split g

example (s x : ℝ) : dial s = s^2 ∧ display x = -x ∧ oldLog (x, s) = x + s := ⟨rfl, rfl, rfl⟩
example :
    let g := display.comp (oldLog.comp (leftMap ℝ dial))
    let a := (rightMap ℝ display).comp ((takeRows oldLog).comp dial)
    Continuous g ∧ (∀ x s, g (x, s) = -(x + s^2)) ∧
    Continuous (takeRows g) ∧ (∀ s x, takeRows g s x = -(x + s^2)) ∧
    (∀ t x, takeRows oldLog t x = x + t) ∧ Continuous (takeRows oldLog) ∧
    Continuous a ∧ takeRows g = a ∧ readRows a = g ∧
    Continuous (readRows a) ∧ (∀ s, readRows a (s, s) = -(s + s^2)) ∧
    Continuous (fun s => readRows a (s, s)) :=
  changedDisplay

/-- info: 'Arche.FunctionSpace.identityTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.FunctionSpace.identityTest

/-- info: 'Arche.FunctionSpace.feedFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.FunctionSpace.feedFamily

/-- info: 'Arche.FunctionSpace.pointwiseIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.FunctionSpace.pointwiseIdentity

/-- info: 'Arche.FunctionSpace.inverseTrips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.FunctionSpace.inverseTrips

/-- info: 'Arche.FunctionSpace.leftLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.FunctionSpace.leftLaws

/-- info: 'Arche.FunctionSpace.rightLaws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.FunctionSpace.rightLaws

/-- info: 'Arche.FunctionSpace.naturality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.FunctionSpace.naturality

/-- info: 'Arche.FunctionSpace.changedDisplay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.FunctionSpace.changedDisplay

-- Do not require a witness in either hom-set to obtain a bijection.
example (X Z W Y D A B : Type*) [TopologicalSpace X] [TopologicalSpace Z]
    [TopologicalSpace W] [TopologicalSpace Y] [TopologicalSpace D] [TopologicalSpace A]
    [TopologicalSpace B] [WeaklyLocallyCompactSpace X] [T2Space X] :
    (∀ g : C(X × Z, Y), readRows (takeRows g) = g) ∧
    (∀ a : C(Z, C(X, Y)), takeRows (readRows a) = a) ∧
    Function.Bijective (takeRows : C(X × Z, Y) → C(Z, C(X, Y))) ∧
    leftMap X (ContinuousMap.id W) = ContinuousMap.id (X × W) ∧
    (∀ (u : C(W, Z)) (u' : C(Z, A)), leftMap X (u'.comp u) = (leftMap X u').comp (leftMap X u)) ∧
    rightMap X (ContinuousMap.id Y) = ContinuousMap.id C(X, Y) ∧
    (∀ (v : C(Y, D)) (v' : C(D, B)), rightMap X (v'.comp v) = (rightMap X v').comp (rightMap X v)) ∧
    (∀ (u : C(W, Z)) (g : C(X × Z, Y)) (v : C(Y, D)),
      takeRows (v.comp (g.comp (leftMap X u))) = (rightMap X v).comp ((takeRows g).comp u)) :=
  assembly X Z W Y D A B

/-- info: 'Arche.FunctionSpace.assembly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Arche.FunctionSpace.assembly

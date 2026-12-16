import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.ZeroDivisors

variable {R : Type*} [Ring R]

example (a : R) : (¬ ∃ x : R, x ≠ 0 ∧ a * x = 0) ↔ Function.Injective (fun x => a * x) :=
  leftTest a

example (h : (1 : R) ≠ 0) : aluffiLeft (0 : R) ∧ ¬ romanLeft (0 : R) ∧
    ¬ Function.Injective (fun x : R => 0 * x) := nonzeroCase h

example (h : (1 : R) = 0) (a : R) :
    a = 0 ∧ ¬ aluffiLeft a ∧ ¬ romanLeft a ∧ Function.Injective (fun x => a * x) :=
  singletonCase h a

example (a : R) : Function.Injective (fun x => a * x) ↔
    ¬ (a ≠ 0 ∧ ∃ x : R, x ≠ 0 ∧ a * x = 0) ∧ (a ≠ 0 ∨ (1 : R) = 0) :=
  romanTest a

example (a : R) (h : (1 : R) ≠ 0) :
    Function.Injective (fun x => a * x) ↔ a ≠ 0 ∧ ¬ romanLeft a :=
  nonzeroTest h a

example (a : R) : (¬ ∃ x : R, x ≠ 0 ∧ x * a = 0) ↔ Function.Injective (fun x => x * a) :=
  rightTest a

example : (∀ x : ℤ, |x| = 0 → x = 0) ∧ ¬ Function.Injective (fun x : ℤ => |x|) ∧
    |(1 : ℤ) + (-1)| = 0 ∧ |(1 : ℤ)| + |(-1 : ℤ)| = 2 := absolute

example :
    P ≠ 0 ∧ N ≠ 0 ∧ P * N = 0 ∧ N * P = N ∧ N * P ≠ 0 ∧ Q ≠ 0 ∧ Q * P = 0 ∧
    aluffiLeft P ∧ romanLeft P ∧ aluffiRight P ∧ romanRight P ∧
    ¬ Function.Injective (fun X => P * X) ∧ ¬ Function.Injective (fun X => X * P) :=
  matrices

example : P = !![(1 : ℤ), 0; 0, 0] ∧ N = !![(0 : ℤ), 0; 1, 0] ∧
    Q = !![(0 : ℤ), 0; 0, 1] := ⟨rfl, rfl, rfl⟩

example (X : Mat) : X * P = 0 ↔ ∀ i, X i 0 = 0 := column X

example : ((1 : R) = 0 ↔ ∀ x : R, x = 0) := collapse

example : aluffiLeft (0 : R) ↔ (1 : R) ≠ 0 := aluffiZero

example (a : R) (h : a ≠ 0) :
    Function.Injective (fun x => a * x) ↔ ¬ (a ≠ 0 ∧ ∃ x : R, x ≠ 0 ∧ a * x = 0) :=
  restrictedTest a h

example (a : R) : romanRight a ↔ a ≠ 0 ∧ ∃ x : R, x ≠ 0 ∧ x * a = 0 := Iff.rfl

open Lean in
run_cmd do
  for (decl, steps) in [
      (``subtractLeft, [``mul_sub]),
      (``leftTest, [``subtractLeft, ``collideLeft]),
      (``nonzeroCase, [``collideLeft, ``zero_mul]),
      (``collapse, [``mul_one, ``mul_zero]),
      (``singletonCase, [``collapse]),
      (``aluffiZero, [``nonzeroCase, ``singletonCase]),
      (``restrictedTest, [``leftTest, ``sameWitness]),
      (``nonzeroTest, [``restrictedTest, ``nonzeroCase]),
      (``romanTest, [``nonzeroTest, ``singletonCase]),
      (``subtractRight, [``sub_mul]),
      (``rightTest, [``subtractRight, ``collideRight]),
      (``absolute, [``abs_eq_zero]),
      (``Arche.ZeroDivisors.forward, [``Matrix.mul_fin_two]),
      (``Arche.ZeroDivisors.backward, [``Matrix.mul_fin_two]),
      (``projectRow, [``Matrix.mul_apply]),
      (``column, [``projectRow]),
      (``newWitness, [``column]),
      (``matrices, [``entries, ``Arche.ZeroDivisors.forward, ``Arche.ZeroDivisors.backward,
        ``newWitness, ``collideLeft, ``collideRight])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do throwError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Cone
open LinearMap (ker range)
open Submodule.Quotient (mk)

example : (∀ x, enter bridge x = (-3*x,x)) ∧
    (∀ y z, leave bridge (y,z) = 2*y + 6*z) ∧
    (leave bridge).comp (enter bridge) = 0 := fold

example : wrong 1 = (3,1) ∧ leave bridge (wrong 1) = 12 ∧
    (leave bridge).comp wrong ≠ 0 := slip

example : (∀ x : ker (enter bridge), x = 0) ∧
    (∀ x : Middle, x = 0) ∧
    (∀ t, t ∈ range (leave bridge) ↔ (2 : ℤ) ∣ t) ∧
    (∃ e : (ℤ ⧸ range (leave bridge)) ≃ₗ[ℤ] ZMod 2, ∀ t : ℤ, e (mk t) = t) ∧
    (mk 1 : ℤ ⧸ range (leave bridge)) ≠ 0 := parity

example : (∀ x : ker (times 3), x = 0) ∧
    (∀ x : ker (times 3), enter bridge x = (0, (x : ℤ))) ∧
    (∀ y z : ℤ, (mk (leave bridge (y,z)) : ℤ ⧸ range (times 6)) =
      upper bridge (mk y)) ∧
    (∀ y : ℤ, upper bridge (mk y) = mk (2*y)) ∧
    upper bridge (mk 1) ≠ mk (-2) ∧ (∀ c, upper bridge c ≠ mk 1) ∧
    ¬ Quasi bridge := connect

example {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    {a : A →ₗ[ℤ] B} {b : C →ₗ[ℤ] D} (f : Square a b) :
    (Strict f → UpTo f) ∧ (UpTo f → Quasi f) := implications f

example : ¬ Strict blank ∧ UpTo blank ∧ Quasi blank := erase
example : ¬ Strict bridge ∧ ¬ UpTo bridge ∧ ¬ Quasi bridge := Arche.Cone.noInverse

example : Quasi projection ∧ ¬ UpTo projection ∧ ¬ Strict projection := project
example (g : ZMod 3 →ₗ[ℤ] ℤ) : g 1 = 0 ∧ red 3 (g 1) ≠ 1 := impossible g

example : (List.range 3).map (fun n => (2 : ℤ)*n) = [0,2,4] ∧
    (∀ n : ℤ, (∃ x, upper bridge x = mk n) ↔ (2 : ℤ) ∣ n) ∧
    (∀ x : ker (times 3), x = 0) := marks.1

example {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    {a : A →ₗ[ℤ] B} {b : C →ₗ[ℤ] D} (f : Square a b) :
    (leave f).comp (enter f) = 0 ∧
    (∀ x : ker a, enter f x = (0, (base f x).val)) ∧
    (∀ y z, (mk (leave f (y,z)) : D ⧸ range b) = upper f (mk y)) :=
  ⟨cancel f, (Arche.Cone.lift f)⟩

open Lean in
run_cmd do
  for (decl, steps) in [
      (``Arche.Cone.cancel,[``Arche.Cone.Square.commute]),
      (``fold,[``Arche.Cone.cancel,``bridge]),
      (``slip,[``wrong,``LinearMap.congr_fun]),
      (``lower,[``Arche.Balance.vanishing,``Arche.Balance.test,``fold]),
      (``Arche.Cone.label,[``Submodule.liftQ,``ZMod.intCast_surjective,``ZMod.intCast_zmod_eq_zero_iff_dvd]),
      (``parity,[``lower,``Arche.Cone.even,``Arche.Cone.label]),
      (``row,[``enter,``leave]),
      (``cycles,[``Arche.Cone.Square.commute]),
      (``base,[``cycles]),
      (``boundaries,[``Arche.Cone.Square.commute]),
      (``upper,[``Submodule.mapQ,``boundaries]),
      (``Arche.Cone.lift,[``Submodule.Quotient.eq]),
      (``connect,[``firstZero,``Arche.Cone.lift,``misses]),
      (``marks,[``fold,``slip,``parity,``row,``connect,``reaches,``firstZero]),
      (``onClasses,[``Submodule.Quotient.mk_surjective,``Submodule.Quotient.eq]),
      (``implications,[``zeroCorrection,``onClasses]),
      (``erase,[``blank,``implications]),
      (``integerRow,[``Arche.CyclicTor.row]),
      (``reduces,[``integerRow]),
      (``projection,[``reduces]),
      (``projected,[``integerRow,``firstZero,``Submodule.Quotient.mk_eq_zero]),
      (``impossible,[``map_smul,``zsmul_eq_mul]),
      (``project,[``projected,``impossible,``implications]),
      (``noInverse,[``connect,``implications]),
      (``undo,[``implications,``erase,``project])] do
    let value ← match ← getConstInfo decl with
      | .thmInfo info => pure info.value
      | .defnInfo info => pure info.value
      | _ => throwError "expected theorem or construction for {decl}"
    for step in steps do
      unless value.getUsedConstants.contains step do logError m!"{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

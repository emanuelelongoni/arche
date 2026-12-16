import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open CategoryTheory Opposite Arche.SlipSquare

example (x y : ℤ) : reader (x, y) = y - x ∧ flipSign x = -x ∧
    exchange (x, y) = (y, x) ∧ diagonal (x, y) = x - y := ⟨rfl, rfl, rfl, rfl⟩

example : reader (4, 7) = 3 ∧ flipSign 3 = -3 ∧ exchange (4, 7) = (7, 4) ∧
    reader (7, 4) = -3 ∧ reader ≫ flipSign = diagonal ∧ exchange ≫ reader = diagonal ∧
    reader ≫ flipSign = exchange ≫ reader := paths
example : (reader ≫ 𝟙 ℤ) (4, 7) = 3 ∧ (exchange ≫ reader) (4, 7) = -3 ∧
    reader ≫ 𝟙 ℤ ≠ exchange ≫ reader := idleFails
#print axioms Arche.SlipSquare.paths
#print axioms Arche.SlipSquare.idleFails

example : op ℤ ⟶ op (ℤ × ℤ) := reader.op
example : op ℤ ⟶ op ℤ := flipSign.op
example : op (ℤ × ℤ) ⟶ op (ℤ × ℤ) := exchange.op
-- Taking the starred reader first really is a type error, not a false equation.
#check_failure reader.op ≫ flipSign.op

example : flipSign.op ≫ reader.op = diagonal.op ∧
    reader.op ≫ exchange.op = diagonal.op ∧
    flipSign.op ≫ reader.op = reader.op ≫ exchange.op := reversed
example : reader (4, 7) = 3 ∧ reader (3, 6) = 3 ∧
    ¬ ∃ t : ℤ ⟶ (ℤ × ℤ), reader ≫ t = 𝟙 (ℤ × ℤ) := collision
#print axioms Arche.SlipSquare.reversed
#print axioms Arche.SlipSquare.collision

example : (∃ j : Over.mk diagonal ⟶ Over.mk flipSign, j.left = reader) ∧
    (∃ j : Over.mk diagonal ⟶ Over.mk reader, j.left = exchange) ∧
    (∃ j : Under.mk reader ⟶ Under.mk diagonal, j.right = flipSign) ∧
    (∃ j : Under.mk exchange ⟶ Under.mk diagonal, j.right = reader) ∧
    (∃ j : Under.mk flipSign.op ⟶ Under.mk diagonal.op, j.right = reader.op) ∧
    (∃ j : Under.mk reader.op ⟶ Under.mk diagonal.op, j.right = exchange.op) :=
  triangles
#print axioms Arche.SlipSquare.triangles

universe u v
variable {C : Type u} [Category.{v} C] {X : C}

example (f : Over X) : ∃ j : f ⟶ Over.mk (𝟙 X), j.left = f.hom ∧ ∀ k, k = j :=
  terminalIdentity f
example (f : Under X) : ∃ j : Under.mk (𝟙 X) ⟶ f, j.right = f.hom ∧ ∀ k, k = j :=
  initialIdentity f
#print axioms Arche.SlipSquare.terminalIdentity
#print axioms Arche.SlipSquare.initialIdentity

example : ∃ a b : Over.mk (𝟙 ℤ) ⟶ Over.mk reader,
    (∀ t : ℤ, a.left t = ((0, t) : ℤ × ℤ)) ∧
    (∀ t : ℤ, b.left t = ((1, t + 1) : ℤ × ℤ)) ∧ a ≠ b :=
  writers
#print axioms Arche.SlipSquare.writers

-- Guard the worked steps. In particular a generic existence theorem would
-- not exercise the forced adapter in either of the two identity arguments.
open Lean in
run_cmd do
  for (decl, steps) in [
      (``paths, [``neg_sub, ``TypeCat.homEquiv]),
      (``idleFails, [``types_congr_hom]),
      (``reversed, [``paths, ``op_comp]),
      (``collision, [``types_congr_hom]),
      (``triangles, [``paths, ``reversed, ``Over.homMk, ``Under.homMk]),
      (``terminalIdentity, [``Over.homMk, ``Over.w, ``Category.comp_id, ``Over.OverMorphism.ext]),
      (``initialIdentity, [``Under.homMk, ``Under.w, ``Category.id_comp, ``Under.UnderMorphism.ext]),
      (``writers, [``Over.homMk, ``sub_zero, ``add_sub_cancel_right, ``types_congr_hom])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do throwError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

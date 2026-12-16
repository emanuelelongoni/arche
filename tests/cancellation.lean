import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open CategoryTheory Arche.Cancellation

example : (false ⟶ true) := fileArrow
example : Mono fileArrow ∧ Epi fileArrow ∧ IsEmpty (true ⟶ false) ∧
    (¬ IsIso fileArrow) ∧ ¬ CategoryTheory.Balanced Bool := filing
#print axioms Arche.Cancellation.filing
example {a b c d : Bool} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    a ≤ c ∧ 𝟙 a ≫ f = f ∧ f ≫ 𝟙 b = f ∧ (f ≫ g) ≫ h = f ≫ g ≫ h :=
  moveLaws f g h
#print axioms Arche.Cancellation.moveLaws

universe u v
variable {A B : Type u}

example (f : A ⟶ B) : Mono f ↔ Function.Injective f := monoSet f
example (f : A ⟶ B) : Epi f ↔ Function.Surjective f := epiSet f
example : CategoryTheory.Balanced (Type u) := balancedSet
example (f : A ⟶ B) [IsEmpty A] :
    Mono f ∧ (IsEmpty B → Epi f ∧ IsIso f) ∧
    (Nonempty B → (¬ Epi f) ∧ IsEmpty (B ⟶ A)) := emptyCases f
example [Nonempty A] [IsEmpty B] : IsEmpty (A ⟶ B) := noEmptyTarget

#print axioms Arche.Cancellation.monoSet
#print axioms Arche.Cancellation.epiSet
#print axioms Arche.Cancellation.balancedSet
#print axioms Arche.Cancellation.emptyCases
#print axioms Arche.Cancellation.noEmptyTarget

example :
    (∀ X : Bool, ∃! _f : false ⟶ X, True) ∧ (∀ X : Bool, ∃! _f : X ⟶ true, True) ∧
    (¬ ∀ X : Bool, ∃! _f : true ⟶ X, True) ∧ (¬ ∀ X : Bool, ∃! _f : X ⟶ false, True) :=
  orderEnds
example (I : Type u) : (∀ X : Type u, ∃! _f : I ⟶ X, True) ↔ IsEmpty I := initialSet I
example (T : Type u) : (∀ X : Type u, ∃! _f : X ⟶ T, True) ↔ ∃! _t : T, True := terminalSet T
#print axioms Arche.Cancellation.orderEnds
#print axioms Arche.Cancellation.initialSet
#print axioms Arche.Cancellation.terminalSet

section
variable {C : Type u} [Category.{v} C] {X Y Z : C}
variable (p : X ⟶ Y) (s : Y ⟶ X) (g h : Y ⟶ Z)
#check_failure g ≫ s
example : (s ≫ p = 𝟙 Y) → Epi p := loop p s
example (sectionEq : s ≫ p = 𝟙 Y) (eq : p ≫ g = p ≫ h) : g = h :=
  (loop p s sectionEq).left_cancellation g h eq
end

example : (writer ≫ reader = 𝟙 ℤ) ∧ Epi reader ∧
    reader (4, 7) = 3 ∧ writer 3 = (3, 6) ∧ reader ≫ writer ≠ 𝟙 (ℤ × ℤ) := slips
#print axioms Arche.Cancellation.loop
#print axioms Arche.Cancellation.slips

example (f : A ⟶ B) : Mono f ↔ Function.Injective f := setPractice.1 f
example (f : A ⟶ B) : Epi f ↔ Function.Surjective f := setPractice.2.1 f
example : CategoryTheory.Balanced (Type u) := setPractice.2.2.1
example (f : A ⟶ B) [IsEmpty A] : Mono f ∧ (IsEmpty B → Epi f ∧ IsIso f) ∧
    (Nonempty B → (¬ Epi f) ∧ IsEmpty (B ⟶ A)) := setPractice.2.2.2.1 f
example [Nonempty A] [IsEmpty B] : IsEmpty (A ⟶ B) := setPractice.2.2.2.2
example (I : Type u) : (∀ X : Type u, ∃! _f : I ⟶ X, True) ↔ IsEmpty I :=
  endpointPractice.2.1 I
example (T : Type u) : (∀ X : Type u, ∃! _f : X ⟶ T, True) ↔ ∃! _t : T, True :=
  endpointPractice.2.2 T
#print axioms Arche.Cancellation.setPractice
#print axioms Arche.Cancellation.endpointPractice

-- Reject a substitution by a generic instance when a worked step is required.
open Lean in
run_cmd do
  for (decl, steps) in [
      (``setPractice, [``monoSet, ``epiSet, ``balancedSet, ``emptyCases, ``noEmptyTarget]),
      (``endpointPractice, [``orderEnds, ``initialSet, ``terminalSet]),
      (``moveLaws, [``Subsingleton.elim, ``le_trans]),
      (``noReturn, [``leOfHom]),
      (``filing, [``noReturn, ``Bool.casesOn, ``Subsingleton.elim]),
      (``monoSet, [``types_congr_hom, ``PUnit.unit, ``Mono.right_cancellation]),
      (``epiSet, [``types_congr_hom, ``Epi.left_cancellation, ``ULift.down]),
      (``balancedSet, [``monoSet, ``epiSet]),
      (``noEmptyTarget, [``isEmptyElim]),
      (``emptyCases, [``monoSet, ``epiSet, ``balancedSet, ``noEmptyTarget]),
      (``orderEnds, [``fileArrow, ``noReturn, ``Bool.casesOn]),
      (``initialSet, [``PEmpty, ``TypeCat.ofHom]),
      (``terminalSet, [``PUnit.unit, ``types_congr_hom]),
      (``loop, [``Category.id_comp, ``Category.assoc, ``congrArg]),
      (``slips, [``Arche.RoundTrips.slips, ``loop, ``TypeCat.homEquiv])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do logError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

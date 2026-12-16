import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open CategoryTheory Arche.InternalGroups

universe u v w
section
variable {C : Type u} [Category.{v} C] (P : Products C) (G : C)
variable (m : P.prod G G ⟶ G) (e : P.one ⟶ G) (i : G ⟶ G)
#check_failure P.rightStep m ≫ P.regroup G
example : (P.regroup G ≫ P.undo G = 𝟙 _) ∧ (P.undo G ≫ P.regroup G = 𝟙 _) :=
  P.roundTrips G
example : P.Internal m e i ↔
    (P.leftStep m ≫ m = P.regroup G ≫ P.rightStep m ≫ m) ∧
    (P.pair (𝟙 G) (P.erase G ≫ e) ≫ m = 𝟙 G) ∧
    (P.pair (P.erase G ≫ e) (𝟙 G) ≫ m = 𝟙 G) ∧
    (P.pair (𝟙 G) i ≫ m = P.erase G ≫ e) ∧
    (P.pair i (𝟙 G) ≫ m = P.erase G ≫ e) := Iff.rfl
end

example {X : Type u} (m : X × X → X) (e : PUnit.{u+1} → X) (i : X → X) :
    sets.Internal (G := X) (↾m) (↾e) (↾i) ↔
    (∀ x y z, m (m (x,y),z) = m (x,m (y,z))) ∧
    (∀ x, m (x,e .unit) = x) ∧ (∀ x, m (e .unit,x) = x) ∧
    (∀ x, m (x,i x) = e .unit) ∧ (∀ x, m (i x,x) = e .unit) :=
  inSets m e i

example {X : Type u} [TopologicalSpace X] (m : X × X → X) (e : PUnit.{u+1} → X) (i : X → X) :
    (∃ (M : TopCat.of (X × X) ⟶ TopCat.of X)
       (E : TopCat.of PUnit.{u+1} ⟶ TopCat.of X)
       (I : TopCat.of X ⟶ TopCat.of X),
      (M : X × X → X) = m ∧ (E : PUnit.{u+1} → X) = e ∧ (I : X → X) = i ∧
      spaces.Internal (G := TopCat.of X) M E I) ↔
    Ordinary m (e .unit) i ∧ Continuous m ∧ Continuous i :=
  inTop m e i

example {X : Type u} (a : X) : ∃! e : PUnit.{u+1} → X, e .unit = a := point a
example {X : Type u} [TopologicalSpace X] (e : PUnit.{u+1} → X) :
    Continuous e := pointContinuous e

example :
    subtractPair (6,4) = 2 ∧ subtractPair (2,1) = 1 ∧
    subtractPair (4,1) = 3 ∧ subtractPair (6,3) = 3 ∧
    ¬ (sets.leftStep (G := ℤ) (↾subtractPair) ≫ ↾subtractPair =
       sets.regroup ℤ ≫ sets.rightStep (G := ℤ) (↾subtractPair) ≫ ↾subtractPair) :=
  Arche.InternalGroups.failure

section
variable {C : Type u} [Category.{v} C] (P : Products C) {G : C}
variable (m : P.prod G G ⟶ G) (x e f : P.one ⟶ G)
example : x ≫ P.erase G ≫ e = e := P.reset x e
example (he : P.UnitLaws m e) :
    P.pair e x ≫ m = x ∧ P.pair x e ≫ m = x := P.atPoint he x
example (he : P.UnitLaws m e) (hf : P.UnitLaws m f) : e = f := P.unitUnique he hf
end

#print axioms Arche.InternalGroups.Products.roundTrips
#print axioms Arche.InternalGroups.Products.unitUnique
#print axioms Arche.InternalGroups.point
#print axioms Arche.InternalGroups.failure
#print axioms Arche.InternalGroups.inSets
#print axioms Arche.InternalGroups.inTop

open Lean in
run_cmd do
  for (decl, steps) in [
      (``Products.readings, [``Arche.PairCodes.sameReadings, ``Products.binary]),
      (``Products.roundTrips, [``Products.readings, ``Products.first, ``Products.second]),
      (``Products.feed, [``Products.unique, ``Products.first, ``Products.second]),
      (``Products.reset, [``Products.terminal, ``Category.assoc]),
      (``Products.atPoint, [``Products.feed, ``Products.reset]),
      (``Products.unitUnique, [``Products.atPoint]),
      (``Arche.InternalGroups.failure, [``Arche.InternalGroups.trace, ``types_congr_hom]),
      (``inSets, [``Arche.InternalGroups.trace, ``types_congr_hom, ``ConcreteCategory.hom_ext]),
      (``pointContinuous, [``point, ``continuous_const]),
      (``forgetDiagrams, [``forgetEquality, ``inSets]),
      (``inTop, [``pointContinuous, ``forgetDiagrams, ``ContinuousMap.continuous])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do logError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

example [TopologicalSpace ℤ] (e : PUnit → ℤ) (i : ℤ → ℤ) :
    ¬ ∃ (M : TopCat.of (ℤ × ℤ) ⟶ TopCat.of ℤ)
        (E : TopCat.of PUnit ⟶ TopCat.of ℤ)
        (I : TopCat.of ℤ ⟶ TopCat.of ℤ),
      (M : ℤ × ℤ → ℤ) = subtractPair ∧ (E : PUnit → ℤ) = e ∧ (I : ℤ → ℤ) = i ∧
      spaces.Internal (G := TopCat.of ℤ) M E I :=
  noTopology e i
#print axioms Arche.InternalGroups.noTopology

example {C : Type u} [Category.{v} C] (P : Products C) (G : C) {X : Type w}
    (m : X × X → X) (e : PUnit.{w+1} → X) (i : X → X) :
    (¬ (sets.leftStep (G := ℤ) (↾subtractPair) ≫ ↾subtractPair =
       sets.regroup ℤ ≫ sets.rightStep (G := ℤ) (↾subtractPair) ≫ ↾subtractPair)) ∧
    ((P.regroup G ≫ P.undo G = 𝟙 _) ∧ (P.undo G ≫ P.regroup G = 𝟙 _)) ∧
    (∀ a : X, ∃! pointName : PUnit.{w+1} → X, pointName .unit = a) ∧
    (sets.Internal (G := X) (↾m) (↾e) (↾i) ↔ Ordinary m (e .unit) i) :=
  paths P G m e i
#print axioms Arche.InternalGroups.paths

open Lean in
run_cmd do
  for (decl, steps) in [
      (``noTopology, [``inTop, ``inSets, ``Arche.InternalGroups.failure]),
      (``Arche.InternalGroups.paths, [``Arche.InternalGroups.failure, ``Products.roundTrips, ``point, ``inSets])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do logError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on {ax}"

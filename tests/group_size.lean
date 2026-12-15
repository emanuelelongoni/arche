import Arche
open CategoryTheory Arche.GroupSize

example : Type := Dots
example : Type := Σ A B : Dots, A ⟶ B
example : Function.Injective dot := differentDots
example (A B : Dots) : (A ⟶ B) ≃ (dot A ⟶ dot B) := keepAll A B
example : ∃ f g : dot true ⟶ dot true,
    f (Multiplicative.ofAdd (1 : ℤ)) = Multiplicative.ofAdd (1 : ℤ) ∧
    g (Multiplicative.ofAdd (1 : ℤ)) = Multiplicative.ofAdd (0 : ℤ) ∧
    (∀ x, f x = x) ∧ (∀ x, g x = Multiplicative.ofAdd (0 : ℤ)) ∧ f ≠ g := loops

#print axioms Arche.GroupSize.loops
#print axioms Arche.GroupSize.differentDots

example (A B : Dots) : (A ⟶ B) ≃ (upDot A ⟶ upDot B) := liftBox A B
example : (Σ A B : Dots, A ⟶ B) ≃ (Σ A B : Dots, upDot A ⟶ upDot B) := liftTriples
example (A : GrpCat.{0}) : liftArrow (𝟙 A) = 𝟙 (copy A) := liftIdle A
example {A B C : GrpCat.{0}} (f : A ⟶ B) (g : B ⟶ C) :
    liftArrow (f ≫ g) = liftArrow f ≫ liftArrow g := liftComposite f g
#print axioms Arche.GroupSize.liftBox
#print axioms Arche.GroupSize.liftTriples

example : Type 1 := GrpCat.{0}
example (A B : GrpCat.{0}) : Type := A ⟶ B
example : Type 1 := Σ A B : GrpCat.{0}, A ⟶ B
example (X : Type) (j : (X → ℤ) → X) : ¬Function.Injective j := diagonal X j
example {I : Type} (F : I → GrpCat.{0}) :
    ∃ G : GrpCat.{0}, ∀ i, ¬ Nonempty (G ≃ F i) := missingGroup F
example {I : Type} (F : I → GrpCat.{0}) :
    ∃ G : GrpCat.{0}, ∀ i, ¬ Nonempty (G ≃* F i) := missingIso F
example : ¬Small.{0} GrpCat.{0} ∧ ¬Small.{0} (Σ A B : GrpCat.{0}, A ⟶ B) := groupSizes

#print axioms Arche.GroupSize.diagonal
#print axioms Arche.GroupSize.missingGroup
#print axioms Arche.GroupSize.missingIso
#print axioms Arche.GroupSize.groupSizes

example : Type 1 := Cat.{0,0}
example (A B : Cat.{0,0}) : Type := A ⟶ B
example : Type 1 := Σ A B : Cat.{0,0}, A ⟶ B
example {I : Type} (F : I → Cat.{0,0}) :
    ∃ C : Cat.{0,0}, ∀ i, ¬ Nonempty (C ≃ F i) := missingCategory F
example : ¬Small.{0} Cat.{0,0} ∧ ¬Small.{0} (Σ A B : Cat.{0,0}, A ⟶ B) := categorySizes
example : Cat.{0,1} := bounded
example : bounded = Cat.of Cat.{0,0} := rfl
#print axioms Arche.GroupSize.missingCategory
#print axioms Arche.GroupSize.categorySizes
#print axioms Arche.GroupSize.bounded

example (A B C : Dots) (f : A ⟶ B) (g : B ⟶ C) :
    keepAll A A (𝟙 A) = 𝟙 (dot A) ∧
    keepAll A C (f ≫ g) = keepAll A B f ≫ keepAll B C g := inherited A B C f g
example : Function.Injective upDot := differentCopies
example (D : Type) (box : D → D → Type 1) (h : ∀ i j, Small.{0} (box i j)) :
    Small.{0} (Σ i j : D, box i j) := collect D box h
example {X : Type} {a b : Discrete X} (f : a ⟶ b) :
    ∃ h : a = b, f = eqToHom h := onlyIdentities f
#print axioms Arche.GroupSize.onlyIdentities
#print axioms Arche.GroupSize.differentCopies
#print axioms Arche.GroupSize.collect
#print axioms Arche.GroupSize.fromRule
#print axioms Arche.GroupSize.inherited
#print axioms Arche.GroupSize.liftIdle
#print axioms Arche.GroupSize.liftComposite

example {G H : GrpCat.{0}} (f : G → H) (rule : ∀ a b, f (a * b) = f a * f b) :
    ∀ x, fromRule (G := G) (H := H) f rule x = f x := fun _ => rfl
example {A B : Dots} (f : A ⟶ B) (x : dot A) :
    liftBox A B f (ULift.up x) = ULift.up (keepAll A B f x) := rfl
example (C : Type 1) [Category.{0} C]
    (miss : ∀ {I : Type} (F : I → C), ¬ Function.Surjective F) :
    ¬ Small.{0} C ∧ ¬ Small.{0} (Σ A B : C, A ⟶ B) := noLists C miss
#print axioms Arche.GroupSize.noLists
#print axioms Arche.GroupSize.escapes

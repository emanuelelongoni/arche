import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.FiniteTowers Arche.Frobenius Arche.TowerReturn
open IntermediateField

example {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P → Q) (g : Q → P)
    (test : ∀ x y, y ≤ f x ↔ x ≤ g y) (x : P) (y : Q) :
    f (g (f x)) = f x ∧ g (f (g y)) = g y := triples f g test x y

example {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {I : Type} {s : Degrees I} (T : Tower s F E) (H : Subgroup Gal(E/F)) :
    ((fixedField H).fixingSubgroup : Set Gal(E/F)) = closure (H : Set Gal(E/F)) :=
  identify T H

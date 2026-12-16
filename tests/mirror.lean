import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Mirror

variable {H : Type*} [Group H] (f : Bool → H)

example (u v : List (Bool × Bool)) :
    value f (u ++ v) = value f u * value f v := joinWords f u v

example {u v : List (Bool × Bool)} (h : FreeGroup.Red.Step u v) :
    value f u = value f v := erasePair f h

example :
    (∃! φ : FreeGroup Bool →* H, ∀ b, φ (FreeGroup.of b) = f b) ∧
    (∀ w, extend f (FreeGroup.mk w) = value f w) := extension f

#print axioms Arche.Mirror.extension

example (r : FreeGroup Bool) :
    ((∃ g : P r →* H, Marked f r g) ↔ extend f r = 1) ∧
    ((∃! g : P r →* H, Marked f r g) ↔ extend f r = 1) ∧
    (∀ g : P r →* H, Marked f r g → g.comp (PresentedGroup.mk {r}) = extend f) :=
  descent f r

#print axioms Arche.Mirror.descent

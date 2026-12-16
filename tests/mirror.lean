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

example (n : ℤ) :
    (∃! φ : FreeGroup Bool →* Equiv.Perm ℤ, ∀ b, φ (FreeGroup.of b) = buttons b) ∧
    extend buttons x = step ∧ extend buttons y = mirror ∧
    extend buttons (x * y * y⁻¹ * x) n = n + 2 ∧
    extend buttons (y * x * y⁻¹) n = n - 1 ∧
    extend buttons (y * x * y⁻¹ * x) = 1 ∧
    (∃! g : P relator →* Equiv.Perm ℤ, Marked buttons relator g) :=
  line n

#print axioms Arche.Mirror.line

open Multiplicative

example : extend (setting 1 1) x = ofAdd 1 ∧ extend (setting 1 1) y = ofAdd 1 ∧
    extend (setting 1 1) relator = ofAdd 2 ∧ ofAdd (2 : ZMod 4) ≠ 1 ∧
    ¬ ∃ g : P relator →* Multiplicative (ZMod 4),
      g.comp (PresentedGroup.mk {relator}) = extend (setting 1 1) :=
  obstruction

example (u v : ZMod 4) :
    ((∃ g : P relator →* Multiplicative (ZMod 4), Marked (setting u v) relator g)
      ↔ u = 0 ∨ u = 2) ∧
    ((∃! g : P relator →* Multiplicative (ZMod 4), Marked (setting u v) relator g)
      ↔ u = 0 ∨ u = 2) ∧
    (¬ ∃ g : P relator →* Multiplicative (ZMod 4), Marked (setting 1 1) relator g) ∧
    (∃! g : P relator →* Multiplicative (ZMod 4), Marked (setting 2 2) relator g) :=
  clock u v

#print axioms Arche.Mirror.obstruction
#print axioms Arche.Mirror.clock

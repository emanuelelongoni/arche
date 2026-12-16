import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open CategoryTheory Arche.PairCodes
universe u v
open Stop
example : Binary left right ∧
    (∃ r s : Unit ⟶ Stop, r () = north ∧ s () = east ∧
     r ≫ left = s ≫ left ∧ r ≠ s) := Arche.ProductSwap.leftAlone
example : Binary left right ∧
    (∃ r s : Unit ⟶ Stop, r () = north ∧ s () = west ∧
     r ≫ right = s ≫ right ∧ r ≠ s) := Arche.ProductSwap.rightAlone

#print axioms Arche.ProductSwap.leftAlone
#print axioms Arche.ProductSwap.rightAlone

open Arche.ProductSwap
section
variable {C : Type u} [Category.{v} C] {X Y P Q : C}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {q₁ : Q ⟶ Y} {q₂ : Q ⟶ X}

example (hp : Binary p₁ p₂) (hq : Binary q₁ q₂) :
    ∃ i : P ≅ Q, i.hom ≫ q₁ = p₂ ∧ i.hom ≫ q₂ = p₁ ∧
      i.inv ≫ p₁ = q₂ ∧ i.inv ≫ p₂ = q₁ ∧
      i.hom ≫ i.inv = 𝟙 P ∧ i.inv ≫ i.hom = 𝟙 Q := triangles hp hq

example (hp : Binary p₁ p₂) (hq : Binary q₁ q₂) :
    Binary p₂ p₁ ∧ (∃ h : P ≅ Q, h.hom ≫ q₁ = p₂ ∧ h.hom ≫ q₂ = p₁) ∧
    Nonempty (Q ≅ P) := reverseCone hp hq

example (hq : Binary q₁ q₂) (h f : P ⟶ Q) (h₁ : h ≫ q₁ = p₂) (h₂ : h ≫ q₂ = p₁)
    (f₁ : f ≫ q₁ = p₂) (f₂ : f ≫ q₂ = p₁) : h = f := agree hq h f h₁ h₂ f₁ f₂
end

#print axioms Arche.ProductSwap.triangles
#print axioms Arche.ProductSwap.reverseCone
#print axioms Arche.ProductSwap.agree

-- The printer's first projection reads a number. The desk's first reads a lamp.
section
variable (F : (Bool × ℕ) ⟶ (ℕ × Bool)) (a : (Bool × ℕ) ⟶ Bool) (c : (ℕ × Bool) ⟶ ℕ)
#check_failure (F ≫ c = a)
end

example :
    ∃ (F : (Bool × ℕ) ⟶ (ℕ × Bool)) (G : (ℕ × Bool) ⟶ (Bool × ℕ)),
      (∀ l n, F (l,n) = (n,l)) ∧ (∀ n l, G (n,l) = (l,n)) ∧
      F ≫ ↾Prod.fst = ↾Prod.snd ∧ F ≫ ↾Prod.snd = ↾Prod.fst ∧
      G ≫ ↾Prod.fst = ↾Prod.snd ∧ G ≫ ↾Prod.snd = ↾Prod.fst ∧
      F (true,7) = (7,true) ∧ G (7,true) = (true,7) ∧
      F ≫ G = 𝟙 _ ∧ G ≫ F = 𝟙 _ := rehearsal

#print axioms Arche.ProductSwap.rehearsal

example :
    ∃ old new : Setting ≅ Stop,
      old.hom ≫ left = first ∧ old.hom ≫ right = second ∧
      (∀ s, old.hom s = turn s) ∧ (∀ t, old.inv t = lamps t) ∧
      new.hom ≫ left = second ∧ new.hom ≫ right = first ∧
      new.inv ≫ first = right ∧ new.inv ≫ second = left ∧
      (∀ x y, new.hom (x,y) = turn (y,x)) ∧ (∀ t, new.inv t = (right t, left t)) ∧
      new.hom ≫ new.inv = 𝟙 Setting ∧ new.inv ≫ new.hom = 𝟙 Stop ∧
      old.hom (false,true) = east ∧ new.hom (false,true) = west ∧
      new.hom (true,false) = east ∧ old.hom (true,false) = west ∧
      old.hom ≠ new.hom := desks

#print axioms Arche.ProductSwap.desks

open Lean in
run_cmd do
  for (decl, steps) in [
      (``leftAlone, [``dial, ``types_congr_hom]),
      (``rightAlone, [``dial, ``types_congr_hom]),
      (``triangles, [``stay, ``Category.assoc]),
      (``reverseCone, [``comparison]),
      (``agree, [``ExistsUnique.unique]),
      (``rehearsal, [``ConcreteCategory.hom_ext]),
      (``desks, [``theatre, ``triangles, ``dial, ``switches, ``lookup, ``ExistsUnique.unique])] do
    let .thmInfo info ← getConstInfo decl | throwError "expected a theorem"
    for step in steps do
      unless info.value.getUsedConstants.contains step do logError "{decl} must use {step}"
    for ax in ← collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        logError "unexpected axiom in {decl}: {ax}"

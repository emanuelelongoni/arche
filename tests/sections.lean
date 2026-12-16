import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open Arche.Sections Multiplicative

section
variable {A G Q : Type*} [AddCommGroup A] [Group G] [Group Q]
  {S : GroupExtension (Multiplicative A) G Q} (s t : S.Section)

example (x : Q) (g : G) (hg : S.rightHom g = x) (a : A) :
    S.inl (ofAdd (act s x a)) = g * S.inl (ofAdd a) * g⁻¹ := lift s hg a
example (x y : Q) (a b : A) :
    act s 1 a = a ∧ act s (x * y) a = act s x (act s y a) ∧
    act s x (a + b) = act s x a + act s x b ∧ Function.Bijective (act s x) ∧
    act s y⁻¹ (act s x⁻¹ a) = act s (x * y)⁻¹ a := laws s x y a b

#print axioms lift
#print axioms laws

example (hs : s 1 = 1) (x y z : Q) :
    (∃! a : A, S.inl (ofAdd a) = s x * s y * (s (x * y))⁻¹) ∧
    factor s 1 y = 0 ∧ factor s x 1 = 0 ∧
    act s x (factor s y z) + factor s x (y * z) = factor s x y + factor s (x * y) z :=
  cocycle s hs x y z

example (hs : s 1 = 1) (ht : t 1 = 1) :
    ∃! c : Q → A, c 1 = 0 ∧ (∀ x, t x = S.inl (ofAdd (c x)) * s x) ∧
      ∀ x y, factor t x y = factor s x y + (c x + act s x (c y) - c (x * y)) :=
  change s t hs ht

example (hs : s 1 = 1) (c : Q → A) (hc : c 1 = 0) :
    ∃ t : S.Section, t 1 = 1 ∧ ∀ x, t x = S.inl (ofAdd (c x)) * s x :=
  make s hs c hc

example (c : Q → A) (x y : Q) :
    act s x (c y) - c (x * y) + c x = c x + act s x (c y) - c (x * y) :=
  sign s c x y
#print axioms cocycle
#print axioms make
#print axioms change
#print axioms sign
end

#print axioms readChange
#print axioms aluffi
#print axioms first
#print axioms lastPair

open Arche.Sections.Room

example (u : ZMod 3 → ZMod 7) (x y : ZMod 3) (a : ZMod 7) :
    act (chooseRoom u) (ofAdd x) a = mult x * a ∧
    factor (chooseRoom u) (ofAdd x) (ofAdd y) = u x + mult x * u y - u (x + y) :=
  ⟨roomAction u x a, rooms u x y⟩

example : givenLift 1 = 1 ∧ straight 1 = 1 ∧
    (∀ x y, straight x * straight y = straight (x * y)) ∧
    (∀ x, straight (ofAdd x) = inc extension (correction x) * givenLift (ofAdd x)) ∧
    (∀ x y, factor givenLift (ofAdd x) (ofAdd y) = old x y ∧
      factor straight (ofAdd x) (ofAdd y) = 0 ∧
      factor straight (ofAdd x) (ofAdd y) - factor givenLift (ofAdd x) (ofAdd y) = delta x y) ∧
    factor givenLift (ofAdd 1) (ofAdd 1) ≠ 0 ∧ Nonempty extension.Splitting := lifts

example : old 1 1 = 3 ∧ old 1 2 = 1 ∧ old 2 1 = 4 ∧ old 2 2 = 6 ∧
    delta 1 1 = 4 ∧ delta 1 2 = 6 ∧ delta 2 1 = 3 ∧ delta 2 2 = 1 := by decide
example : (∀ x, old x 0 = 0 ∧ old 0 x = 0 ∧ delta x 0 = 0 ∧ delta 0 x = 0) := by decide

example : rightLift 1 = 1 ∧ (∀ x, rightLift (ofAdd x) = inc extension (leftData x) * straight (ofAdd x)) ∧
    leftData 2 = 4 ∧ rightData 2 = 1 ∧ leftData 2 ≠ rightData 2 ∧
    factor rightLift (ofAdd 1) (ofAdd 1) - factor straight (ofAdd 1) (ofAdd 1) = 3 ∧
    prediction leftData = 3 ∧ -prediction leftData = 4 ∧ prediction rightData = 6 := side

#print axioms roomAction
#print axioms rooms
#print axioms lifts
#print axioms side

example {A Q : Type*} [AddCommGroup A] [Group Q] (ρ : Q → A → A)
    (c : Q → A) (x y : Q) :
    ρ x (c y) - c (x * y) + c x = c x + ρ x (c y) - c (x * y) :=
  reorder ρ c x y

example : givenLift (ofAdd 1) * givenLift (ofAdd 1) = atRoom 3 2 ∧
    givenLift (ofAdd 2) = atRoom 0 2 ∧
    ¬ (∀ x y, givenLift x * givenLift y = givenLift (x * y)) ∧
    Nonempty extension.Splitting := miss

example (x y : ZMod 3) :
    delta x y = mult x * correction y - correction (x + y) + correction x :=
  compareChange x y

#print axioms reorder
#print axioms miss
#print axioms compareChange

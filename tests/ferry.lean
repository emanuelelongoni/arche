import Arche
import TauCeti.CategoryTheory.ActionAsFunctor.Basic
import TauCeti.CategoryTheory.Yoneda

open CategoryTheory Arche.Ferry

universe u v w

section
variable {C : Type u} [Category.{v} C] {X Y Z P E : C}
    (f : X ⟶ Z) (g : Y ⟶ Z) (l : P ⟶ X) (r : P ⟶ Y) (e : E ⟶ P)

example (h k : P ⟶ Z) (he : Equalises h k e) :
    ∀ (T : C) (a b : T ⟶ E), a ≫ e = b ≫ e → a = b :=
  cancel he

example (hp : Arche.PairCodes.Binary l r) (he : Equalises (l ≫ f) (r ≫ g) e) :
    (e ≫ l) ≫ f = (e ≫ r) ≫ g ∧
    ∀ (T : C) (a : T ⟶ X) (b : T ⟶ Y), a ≫ f = b ≫ g →
      ∃! v : T ⟶ E, v ≫ e ≫ l = a ∧ v ≫ e ≫ r = b ∧ v ≫ (e ≫ l) ≫ f = a ≫ f :=
  square f g hp he

example
    (products : ∀ X Y : C, ∃ (P : C) (l : P ⟶ X) (r : P ⟶ Y), Arche.PairCodes.Binary l r)
    (forks : ∀ (A B : C) (h k : A ⟶ B), ∃ (E : C) (e : E ⟶ A), Equalises h k e) :
    ∀ (X Y Z : C) (f : X ⟶ Z) (g : Y ⟶ Z),
    ∃ (E : C) (p : E ⟶ X) (q : E ⟶ Y), p ≫ f = q ≫ g ∧
      ∀ (T : C) (a : T ⟶ X) (b : T ⟶ Y), a ≫ f = b ≫ g →
        ∃! v : T ⟶ E, v ≫ p = a ∧ v ≫ q = b :=
  everyCorner products forks
end

section
variable {X Y Z : Type u} (f : X → Z) (g : Y → Z)

example :
    f ∘ train f g = g ∘ sailing f g ∧
    ∀ (T : Type u) (a : T → X) (b : T → Y), f ∘ a = g ∘ b →
      ∃! v : T → {xy : X × Y // f xy.1 = g xy.2},
        train f g ∘ v = a ∧ sailing f g ∘ v = b := book f g

example : IsEmpty (Tickets f g) ↔ ¬ ∃ z, z ∈ Set.range f ∧ z ∈ Set.range g :=
  noSlot f g

example (z : Z) : IsEmpty (Tickets f (fun _ : PUnit.{u+1} => z)) ↔ z ∉ Set.range f :=
  noTrain f z

example (empty : IsEmpty (Tickets f g)) (T : Type u) :
    (∃ (a : T → X) (b : T → Y), f ∘ a = g ∘ b) ↔ IsEmpty T := emptyTour f g empty T
end

open Station Slot
example : arrival beech = arrival cedar ∧ arrival beech = noon ∧ beech ≠ cedar ∧
    ¬ Function.Injective (fun t : Tickets arrival (atTime noon) => arrival t.val.1) :=
  lostTrain

example : (∀ x y, arrival x = atTime noon y ↔
    (x, y) = (beech, PUnit.unit) ∨ (x, y) = (cedar, PUnit.unit)) ∧
    arrival ash ≠ atTime noon PUnit.unit ∧
    IsEmpty (Tickets arrival (atTime dusk)) := timetable

section
variable {X Y Z : Type u} [Group X] [Group Y] [Group Z]
    (f : X →* Z) (g : Y →* Z)

example (x : X) (y : Y) : (x,y) ∈ matching f g ↔ f x = g y := Iff.rfl
example : (1, 1) ∈ matching f g := permanent f g
example :
    f.comp (left f g) = g.comp (right f g) ∧
    ∀ (T : Type u) [Group T] (a : T →* X) (b : T →* Y), f.comp a = g.comp b →
      ∃! v : T →* matching f g, (left f g).comp v = a ∧ (right f g).comp v = b :=
  groupSquare f g

example [Subsingleton Y] :
    f.comp f.ker.subtype = g.comp (1 : f.ker →* Y) ∧
    ∀ (T : Type u) [Group T] (a : T →* X) (b : T →* Y), f.comp a = g.comp b →
      ∃! v : T →* f.ker, f.ker.subtype.comp v = a ∧ (1 : f.ker →* Y).comp v = b :=
  kernelSquare f g
end

#print axioms Arche.Ferry.cancel
#print axioms Arche.Ferry.square
#print axioms Arche.Ferry.everyCorner
#print axioms Arche.Ferry.agreement
#print axioms Arche.Ferry.book
#print axioms Arche.Ferry.noSlot
#print axioms Arche.Ferry.noTrain
#print axioms Arche.Ferry.emptyTour
#print axioms Arche.Ferry.lostTrain
#print axioms Arche.Ferry.timetable
#print axioms Arche.Ferry.matching
#print axioms Arche.Ferry.permanent
#print axioms Arche.Ferry.groupSquare
#print axioms Arche.Ferry.kernelSquare

#print axioms Arche.Ferry.listAnswer
#print axioms Arche.Ferry.tourAnswer
#print axioms Arche.Ferry.groupAnswer
#print axioms Arche.Ferry.backAtDusk

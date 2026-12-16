import Arche
import TauCeti.CategoryTheory.Yoneda

open CategoryTheory Opposite Arche.Yoneda
universe u v
variable {C : Type u} [Category.{v} C] (A B : C) (F : C ⥤ Type v)

-- Require the two actual functions, at the variance and universes of the text.
example (α : coyoneda.obj (op A) ⟶ F) :
    core A F α = α.app A (𝟙 A) := rfl
example (e : F.obj A) (X : C) (g : A ⟶ X) :
    ((core A F).symm e).app X g = F.map g e := rfl
example (e : F.obj A) : core A F ((core A F).symm e) = e := readBuilt A F e
example (α : coyoneda.obj (op A) ⟶ F) :
    (core A F).symm (core A F α) = α := buildRead A F α
example : core A F = (Functor.CorepresentableBy.coyoneda (op A)).natTransEquiv F :=
  tau A F
example (α : coyoneda.obj (op A) ⟶ coyoneda.obj (op B)) :
    ∃! f : B ⟶ A, ∀ (X : C) (g : A ⟶ X), α.app X g = f ≫ g := restricted A B α

#print axioms post
#print axioms pre
#print axioms natural
#print axioms readBuilt
#print axioms chase
#print axioms buildRead
#print axioms core
#print axioms restricted
#print axioms tau

example (S : Type u) :
    Nonempty (𝟭 (Type u) ≅ coyoneda.obj (op S)) ↔ ∃ a : S, ∀ b : S, b = a :=
  represents S
example (S : Type u) (a : S) (only : ∀ b : S, b = a) (X : Type u) (g : S ⟶ X) (x : X) (b : S) :
    (represent S a only).inv.app X g = g a ∧
    TypeCat.Hom.hom (X := S) (Y := X) ((represent S a only).hom.app X x) b = x := ⟨rfl, rfl⟩

#print axioms represent
#print axioms represents

example : (∀ (X : Type) (g : Bool ⟶ X), pick g = g false ∨ pick g = g true) ∧
    pick ((𝟙 Bool) ≫ addGreen) = some true ∧ addGreen (pick (𝟙 Bool)) = some false ∧
    ¬ ∀ (X Y : Type) (g : Bool ⟶ X) (j : X ⟶ Y), pick (g ≫ j) = j (pick g) :=
  palette

#print axioms forced
#print axioms evaluate
#print axioms palette
example :
    (∀ (b : Bool) (X : Type) (g : Bool ⟶ X), (poster b).app X g = g b) ∧
    poster false ≠ poster true ∧
    (∀ α : coyoneda.obj (op Bool) ⟶ 𝟭 (Type), α = poster false ∨ α = poster true) ∧
    (∀ α : coyoneda.obj (op Bool) ⟶ 𝟭 (Type), α.app Bool (𝟙 Bool) = false →
      α.app (Option Bool) addGreen = some false) := gallery

#print axioms gallery

example : 𝟭 (Type u) ≅ coyoneda.obj (op (PUnit : Type u)) := point
#print axioms point

example (c : ∀ X : Type, (Bool ⟶ X) → X) :
    (∀ (X Y : Type) (g : Bool ⟶ X) (j : X ⟶ Y), c Y (g ≫ j) = j (c X g)) ↔
      ∃ b : Bool, ∀ (X : Type) (g : Bool ⟶ X), c X g = g b := classify c
#print axioms classify

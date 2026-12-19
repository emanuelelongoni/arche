import Arche.Lessons.Category.StructuredCategories

/-!
The sets with a given property, with all functions between them. The categories of finite, of countable
and of nonempty sets are examples. They are used by the certificates of issues 506, 507, 514, 523 and 525.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.SetsWithProperty

open CategoryTheory ConcreteCategories StructuredCategories

universe u

/-- The sets with a property `P`, with all functions between them. -/
def Some (P : Type u → Prop) : Type (u + 1) := {X : Type u // P X}

instance (P : Type u → Prop) : Category.{u} (Some P) :=
  (cat (finite_sets.{u + 1, u}.1 {X : Type u // P X} Subtype.val)).toCategory

variable {P : Type u → Prop}

/-- Any function is an arrow. -/
def arrow {X Y : Some P} (f : X.1 → Y.1) : X ⟶ Y :=
  (⟨f, trivial⟩ : Arrow (U := fun X : {X : Type u // P X} => X.1) (fun _ _ _ => True) X Y)

/-- The function of an arrow. -/
def fn {X Y : Some P} (f : X ⟶ Y) : X.1 → Y.1 :=
  Arrow.fn (U := fun X : {X : Type u // P X} => X.1) (Adm := fun _ _ _ => True) f

theorem arrow_eq {X Y : Some P} {f g : X ⟶ Y} (h : ∀ x, fn f x = fn g x) : f = g :=
  Arrow.eq (U := fun X : {X : Type u // P X} => X.1) (Adm := fun _ _ _ => True) h

/-- The category of finite sets. -/
abbrev FinSets := Some (Finite : Type u → Prop)

end Arche.Lessons.Category.SetsWithProperty

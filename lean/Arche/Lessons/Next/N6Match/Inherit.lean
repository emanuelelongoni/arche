import Arche.Lessons.Category.Universal
import Arche.Lessons.Next.N6Match.Fibres

/-!
Which properties of a map are passed on to its pullback. In Lean `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Match.Inherit

open CategoryTheory Arche.Lessons.Category.Universal Fibres

universe u v w v' u'

/-- The map takes only one value. -/
def Constant {A : Type u} {B : Type v} (h : A → B) : Prop := ∀ a a', h a = h a'

/-- Step 1. Each fibre of `p` is a copy of a fibre of `g`. -/
theorem finite_fibres {X : Type u} {Y : Type v} {Z : Type w} (f : X → Z) (g : Y → Z)
    (h : ∀ z, Finite (Fibre g z)) (x : X) : Finite (Fibre (first f g) x) :=
  have := h (f x)
  Finite.of_equiv _ (copy f g x).symm

/-- Step 2, for (b). The set `X` has two elements, `Y` and `Z` have one. -/
def two : Bool → Unit := fun _ => ()
def one : Unit → Unit := fun _ => ()

theorem constant_fails :
    Constant one ∧ Function.Bijective (first two one) ∧ ¬ Constant (first two one) := by
  have bij : Function.Bijective (first two one) :=
    ⟨fun s t h => Subtype.ext (Prod.ext h rfl), fun x => ⟨⟨(x, ()), rfl⟩, rfl⟩⟩
  refine ⟨fun _ _ => rfl, bij, fun h => ?_⟩
  obtain ⟨s, hs⟩ := bij.2 true
  obtain ⟨t, ht⟩ := bij.2 false
  exact Bool.noConfusion (hs.symm.trans ((h s t).trans ht))

/-- Step 2, for (c). The inclusion of `{0}` in `{0, 1}`, used for `f` and for `g`. -/
def zero : ({0} : Set (Fin 2)) → Fin 2 := Subtype.val

theorem not_surjective_fails :
    ¬ Function.Surjective zero ∧ Function.Surjective (first zero zero) := by
  refine ⟨fun h => ?_, fun x => ⟨⟨(x, x), rfl⟩, rfl⟩⟩
  obtain ⟨⟨y, hy⟩, e⟩ := h 1
  have hy : y = 0 := hy
  have e : y = 1 := e
  exact absurd (hy.symm.trans e) (by decide)

/-- Step 3. The arrows `1` and `s ∘ f` match, so there is an arrow into the pullback. -/
theorem section_passes {C : Type u'} [Category.{v'} C] {X Y Z P : C} {f : X ⟶ Z} {g : Y ⟶ Z}
    {p : P ⟶ X} {q : P ⟶ Y} (h : Pullback f g p q) (s : Z ⟶ Y) (hs : s ≫ g = 𝟙 Z) :
    ∃ t : X ⟶ P, t ≫ p = 𝟙 X := by
  have square : 𝟙 X ≫ f = (f ≫ s) ≫ g := by
    rw [Category.id_comp, Category.assoc, hs, Category.comp_id]
  obtain ⟨t, ht, _⟩ := h.mediate X (𝟙 X) (f ≫ s) square
  exact ⟨t, ht.1⟩

/-- Step 3 for functions. The section is `x ↦ (x, s(f(x)))`. -/
theorem section_of_sets {X : Type u} {Y : Type v} {Z : Type w} (f : X → Z) (g : Y → Z) (s : Z → Y)
    (hs : ∀ z, g (s z) = z) : ∃ t : X → Pairs f g, ∀ x, first f g (t x) = x :=
  ⟨fun x => ⟨(x, s (f x)), (hs (f x)).symm⟩, fun _ => rfl⟩

/-- **x.cat.match.inherit.solution.** The properties (a) and (d) pass on, (b) and (c) do not, and (d)
passes on in every category. -/
theorem solution :
    -- (a)
    (∀ {X : Type u} {Y : Type v} {Z : Type w} (f : X → Z) (g : Y → Z),
      (∀ z, Finite (Fibre g z)) → ∀ x, Finite (Fibre (first f g) x)) ∧
    -- (b), with the example
    ((Constant one ∧ Function.Bijective (first two one) ∧ ¬ Constant (first two one)) ∧
      ¬ ∀ {X Y Z : Type} (f : X → Z) (g : Y → Z), Constant g → Constant (first f g)) ∧
    -- (c), with the example
    ((¬ Function.Surjective zero ∧ Function.Surjective (first zero zero)) ∧
      ¬ ∀ {X Y Z : Type} (f : X → Z) (g : Y → Z),
        ¬ Function.Surjective g → ¬ Function.Surjective (first f g)) ∧
    -- (d)
    (∀ {X : Type u} {Y : Type v} {Z : Type w} (f : X → Z) (g : Y → Z),
      (∃ s : Z → Y, ∀ z, g (s z) = z) → ∃ t : X → Pairs f g, ∀ x, first f g (t x) = x) ∧
    -- (e)
    (∀ {C : Type u'} [Category.{v'} C] {X Y Z P : C} (f : X ⟶ Z) (g : Y ⟶ Z) (p : P ⟶ X) (q : P ⟶ Y),
      Pullback f g p q → (∃ s : Z ⟶ Y, s ≫ g = 𝟙 Z) → ∃ t : X ⟶ P, t ≫ p = 𝟙 X) :=
  ⟨finite_fibres,
    ⟨constant_fails, fun claim => constant_fails.2.2 (claim two one constant_fails.1)⟩,
    ⟨not_surjective_fails, fun claim =>
      claim zero zero not_surjective_fails.1 not_surjective_fails.2⟩,
    fun f g ⟨s, hs⟩ => section_of_sets f g s hs,
    fun _ _ _ _ h ⟨s, hs⟩ => section_passes h s hs⟩

end Arche.Lessons.Next.N6Match.Inherit

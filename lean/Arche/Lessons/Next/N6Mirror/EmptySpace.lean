import Arche.Lessons.First.W3Natural.Equivalences
import Arche.Lessons.Category.FormalDuality
import Mathlib.Topology.Category.TopCat.Basic

/-!
The category of topological spaces is not equivalent to its opposite, because every arrow to an
initial object is an isomorphism among spaces and not in the opposite category.
In Lean `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Mirror.EmptySpace

open CategoryTheory Opposite
open Arche.Lessons.First.W3Natural.Equivalences (Initial Terminal)

universe u v w

/-- The sentence: every arrow whose target is an initial object is an isomorphism. -/
def Sentence (C : Type w) [Category.{v} C] : Prop :=
  ∀ (X A : C) (f : X ⟶ A), Initial A → IsIso f

/-! ### Step 1: the sentence is true for spaces -/

/-- The empty space. -/
abbrev empty : TopCat.{u} := TopCat.of PEmpty

/-- From an empty space there is exactly one map to each space. -/
theorem initial_of_isEmpty (A : TopCat.{u}) [IsEmpty A] : Initial A := fun _ =>
  ⟨TopCat.ofHom ⟨isEmptyElim, continuous_of_const fun a => isEmptyElim a⟩,
    fun _ => TopCat.hom_ext (ContinuousMap.ext fun a => isEmptyElim a)⟩

/-- An initial space is isomorphic to the empty space, so it is empty. -/
theorem isEmpty_of_initial {A : TopCat.{u}} (hA : Initial A) : IsEmpty A := by
  obtain ⟨f, -⟩ := hA empty
  exact ⟨fun a => (f a).elim⟩

/-- Step 1. A space with a map to an empty space has no points, and a map between two empty spaces
is a homeomorphism. -/
theorem spaces_sentence : Sentence TopCat.{u} := by
  intro X A f hA
  have : IsEmpty A := isEmpty_of_initial hA
  have : IsEmpty X := ⟨fun x => isEmptyElim (f x)⟩
  obtain ⟨g, -⟩ := initial_of_isEmpty A X
  exact ⟨g, TopCat.hom_ext (ContinuousMap.ext fun x => isEmptyElim x),
    TopCat.hom_ext (ContinuousMap.ext fun a => isEmptyElim a)⟩

/-! ### Step 2: it is false in the opposite category -/

/-- The space with one point. -/
abbrev point : TopCat.{u} := TopCat.of PUnit

/-- A space with two points. -/
abbrev two : TopCat.{u} := TopCat.of (ULift.{u} Bool)

theorem point_terminal : Terminal point.{u} := fun _ =>
  ⟨TopCat.ofHom (ContinuousMap.const _ PUnit.unit),
    fun _ => TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)⟩

/-- A map from the point to the space with two points. -/
abbrev intoTwo : point.{u} ⟶ two.{u} := TopCat.ofHom (ContinuousMap.const _ ⟨true⟩)

/-- It is not a homeomorphism: it does not reach the other point. -/
theorem intoTwo_not_iso : ¬ IsIso intoTwo.{u} := by
  rintro ⟨g, -, h⟩
  have : (⟨true⟩ : ULift.{u} Bool) = ⟨false⟩ :=
    ConcreteCategory.congr_hom h (⟨false⟩ : ULift.{u} Bool)
  exact absurd (congrArg ULift.down this) (by decide)

/-- Step 2. A terminal space is initial in the opposite category, so the sentence would say that
every map from the point is a homeomorphism. -/
theorem opposite_not_sentence : ¬ Sentence TopCat.{u}ᵒᵖ := by
  intro h
  have opp : Initial (op point.{u}) :=
    ((Category.FormalDuality.notions (𝟙 point.{u})).2.2.2 point).2.1 point_terminal
  exact intoTwo_not_iso
    ((Category.FormalDuality.notions intoTwo.{u}).2.2.1.1.2 (h _ _ intoTwo.{u}.op opp))

/-! ### Step 3: an equivalence carries the sentence over -/

/-- Step 3. `D(A)` is initial, so `D(f)` is an isomorphism, and so is `f`. -/
theorem carry {C : Type w} [Category.{v} C] {C' : Type w} [Category.{v} C'] (D : C ⥤ C')
    [D.IsEquivalence] (h : Sentence C') : Sentence C := by
  intro X A f hA
  have keeps := First.W3Natural.Equivalences.equivalence_keeps D f
  have keepsA := First.W3Natural.Equivalences.equivalence_keeps D (𝟙 A)
  exact keeps.1.1.2 (h _ _ (D.map f) (keepsA.2.2.1.1 hA))

/-- `cat.mirror.spaces.proof`. The category of topological spaces and continuous maps is not
equivalent to its opposite category, in whichever direction the equivalence is read. -/
theorem spaces : IsEmpty (TopCat.{u} ≌ TopCat.{u}ᵒᵖ) ∧ IsEmpty (TopCat.{u}ᵒᵖ ≌ TopCat.{u}) := by
  have main (D : TopCat.{u}ᵒᵖ ⥤ TopCat.{u}) [D.IsEquivalence] : False :=
    opposite_not_sentence (carry D spaces_sentence)
  exact ⟨⟨fun e => main e.inverse⟩, ⟨fun e => main e.functor⟩⟩

end Arche.Lessons.Next.N6Mirror.EmptySpace

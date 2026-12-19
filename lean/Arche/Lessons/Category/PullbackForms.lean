import Mathlib.CategoryTheory.Category.Basic

/-!
For cat.pullback.two-forms, Lean's `a ≫ f` is the prose `f ∘ a`.
The two source positions retain separate legs even when the arrows coincide.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.PullbackForms

open CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C] {X Y Z : C}

/-- cat.pullback.two-forms, step 1 input: a compatible pair. -/
structure Square (f : X ⟶ Z) (g : Y ⟶ Z) (T : C) where
  a : T ⟶ X
  b : T ⟶ Y
  comm : a ≫ f = b ≫ g

/-- cat.pullback.two-forms, step 2 input: a cone with its diagonal. -/
@[ext]
structure Cone (f : X ⟶ Z) (g : Y ⟶ Z) (T : C) where
  a : T ⟶ X
  b : T ⟶ Y
  c : T ⟶ Z
  left : a ≫ f = c
  right : b ≫ g = c

variable {f : X ⟶ Z} {g : Y ⟶ Z}

/-- cat.pullback.two-forms, step 4: the two square equations. -/
def Square.Mediates {E T : C} (e : Square f g E) (t : Square f g T) (v : T ⟶ E) : Prop :=
  v ≫ e.a = t.a ∧ v ≫ e.b = t.b

/-- cat.pullback.two-forms, step 4: all three cone equations. -/
def Cone.Mediates {E T : C} (e : Cone f g E) (t : Cone f g T) (v : T ⟶ E) : Prop :=
  v ≫ e.a = t.a ∧ v ≫ e.b = t.b ∧ v ≫ e.c = t.c

/-- cat.pullback.two-forms, step 5 hypothesis: universal square. -/
def Square.IsUniversal {E : C} (e : Square f g E) : Prop :=
  ∀ (T : C) (t : Square f g T), ∃! v : T ⟶ E, e.Mediates t v

/-- cat.pullback.two-forms, step 6 hypothesis: limiting cone. -/
def Cone.IsLimiting {E : C} (e : Cone f g E) : Prop :=
  ∀ (T : C) (t : Cone f g T), ∃! v : T ⟶ E, e.Mediates t v

variable {E T : C}

/-- cat.pullback.two-forms.proof, step 1: supply the common composite. -/
def Square.complete (s : Square f g T) : Cone f g T :=
  ⟨s.a, s.b, s.a ≫ f, rfl, s.comm.symm⟩

/-- cat.pullback.two-forms.proof, step 2: equate the paths via the diagonal. -/
def Cone.forget (c : Cone f g T) : Square f g T :=
  ⟨c.a, c.b, c.left.trans c.right.symm⟩

/-- cat.pullback.two-forms.proof, step 3: both original legs remain. -/
theorem forget_complete (s : Square f g T) : s.complete.forget = s := rfl

/-- cat.pullback.two-forms.proof, step 3: recover the original diagonal. -/
theorem complete_forget (c : Cone f g T) : c.forget.complete = c :=
  Cone.ext rfl rfl c.left

/-- cat.pullback.two-forms.proof, step 4: mediation preserves the diagonal. -/
theorem automatic (e : Cone f g E) (t : Cone f g T) (v : T ⟶ E) :
    e.forget.Mediates t.forget v ↔ e.Mediates t v := by
  constructor
  · intro h
    refine ⟨h.1, h.2, ?_⟩
    calc
      v ≫ e.c = v ≫ (e.a ≫ f) := congrArg (v ≫ ·) e.left.symm
      _ = (v ≫ e.a) ≫ f := (Category.assoc v e.a f).symm
      _ = t.a ≫ f := congrArg (· ≫ f) h.1
      _ = t.c := t.left
  · exact fun h => ⟨h.1, h.2.1⟩

/-- cat.pullback.two-forms.proof, step 5: extend the witness and restrict rivals. -/
theorem to_cone (e : Square f g E) : e.IsUniversal → e.complete.IsLimiting := by
  intro he T t
  obtain ⟨v, hv, unique⟩ := he T t.forget
  refine ⟨v, (automatic e.complete t v).mp hv, ?_⟩
  intro w hw
  exact unique w ⟨hw.1, hw.2.1⟩

/-- cat.pullback.two-forms.proof, step 6: extend each rival before using uniqueness. -/
theorem to_square (c : Cone f g E) : c.IsLimiting → c.forget.IsUniversal := by
  intro hc T t
  obtain ⟨v, hv, unique⟩ := hc T t.complete
  refine ⟨v, ⟨hv.1, hv.2.1⟩, ?_⟩
  intro w hw
  exact unique w ((automatic c t.complete w).mp hw)

/-- cat.pullback.two-forms.proof, step 7: use both inverses to finish cat.pullback.two-forms. -/
theorem two_forms (f : X ⟶ Z) (g : Y ⟶ Z) :
    (∀ (T : C) (s : Square f g T), s.complete.forget = s) ∧
    (∀ (T : C) (c : Cone f g T), c.forget.complete = c) ∧
    (∀ (E T : C) (e : Cone f g E) (t : Cone f g T) (v : T ⟶ E),
      (v ≫ e.a = t.a ∧ v ≫ e.b = t.b) ↔
      (v ≫ e.a = t.a ∧ v ≫ e.b = t.b ∧ v ≫ e.c = t.c)) ∧
    (∀ (E : C) (e : Square f g E), e.IsUniversal ↔ e.complete.IsLimiting) ∧
    (∀ (E : C) (c : Cone f g E), c.IsLimiting ↔ c.forget.IsUniversal) := by
  refine ⟨fun _ => forget_complete, fun _ => complete_forget, fun _ _ => automatic, ?_, ?_⟩
  · intro E e
    refine ⟨to_cone e, fun h => ?_⟩
    have hu := to_square e.complete h
    rw [forget_complete] at hu
    exact hu
  · intro E c
    refine ⟨to_square c, fun h => ?_⟩
    have hl := to_cone c.forget h
    rw [complete_forget] at hl
    exact hl

end Arche.Lessons.Category.PullbackForms

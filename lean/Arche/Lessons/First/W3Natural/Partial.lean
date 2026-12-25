import Arche.Lessons.First.W3Natural.Equivalences
import Mathlib.CategoryTheory.Category.PartialFun

/-!
Partial functions and pointed sets. The set `P(X)` is `Option X`, with the new element `none`.
The categories are Mathlib's `PartialFun` and `Pointed`. Mathlib's functor between them and its
equivalence are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W3Natural.Partial

open CategoryTheory Arche.Lessons.First.W3Natural.Equivalences

universe u

/-! ### Step 1: the functor -/

open Classical in
/-- `P(f)`: the value `f(x)` where `f` is defined, and the base point everywhere else. -/
noncomputable def total {X Y : Type u} (f : X →. Y) : Option X → Option Y
  | none => none
  | some x => if h : (f x).Dom then some ((f x).get h) else none

theorem total_defined {X Y : Type u} (f : X →. Y) (x : X) (h : (f x).Dom) :
    total f (some x) = some ((f x).get h) := dite_eq_left h

theorem total_undefined {X Y : Type u} (f : X →. Y) (x : X) (h : ¬ (f x).Dom) :
    total f (some x) = none := dite_eq_right h

theorem total_id (X : Type u) : total (PFun.id X) = id := by
  funext o
  cases o with
  | none => rfl
  | some x => exact total_defined (PFun.id X) x trivial

/-- If `f(x)` and `g(f(x))` are defined, both sides are `g(f(x))`. Otherwise both are the base
point. -/
theorem total_comp {X Y Z : Type u} (f : X →. Y) (g : Y →. Z) :
    total (g.comp f) = total g ∘ total f := by
  funext o
  cases o with
  | none => rfl
  | some x =>
    change total (g.comp f) (some x) = total g (total f (some x))
    by_cases hf : (f x).Dom
    · rw [total_defined f x hf]
      by_cases hg : (g ((f x).get hf)).Dom
      · rw [total_defined g _ hg]
        exact total_defined (g.comp f) x ⟨hf, hg⟩
      · rw [total_undefined g _ hg]
        exact total_undefined (g.comp f) x fun h => hg h.2
    · rw [total_undefined f x hf]
      exact total_undefined (g.comp f) x fun h => hf h.1

/-- The functor `P`. -/
noncomputable def P : PartialFun.{u} ⥤ Pointed.{u} where
  obj X := ⟨Option X, none⟩
  map f := ⟨total f, rfl⟩
  map_id X := Pointed.Hom.ext (total_id X)
  map_comp f g := Pointed.Hom.ext (total_comp f g)

/-! ### Step 2: full and faithful -/

/-- `h = P(f)` exactly if `f` is defined at those `x` with `h(x) ≠ ∗` and has the value `h(x)`
there. -/
theorem total_eq_iff {X Y : Type u} (f : X →. Y) (h : Option X → Option Y) (base : h none = none) :
    total f = h ↔ ∀ x, ((f x).Dom ↔ h (some x) ≠ none) ∧
      ∀ d : (f x).Dom, some ((f x).get d) = h (some x) := by
  constructor
  · rintro rfl x
    refine ⟨⟨fun d => ?_, fun ne => ?_⟩, fun d => (total_defined f x d).symm⟩
    · rw [total_defined f x d]; exact Option.some_ne_none _
    · by_contra d
      exact ne (total_undefined f x d)
  · intro H
    funext o
    cases o with
    | none => exact base.symm
    | some x =>
      by_cases d : (f x).Dom
      · rw [total_defined f x d]; exact (H x).2 d
      · rw [total_undefined f x d]
        by_contra ne
        exact d ((H x).1.mpr fun e => ne e.symm)

/-- There is exactly one such `f`. -/
theorem exactly_one {X Y : Type u} (h : Option X → Option Y) (base : h none = none) :
    ∃ f : X →. Y, total f = h ∧ ∀ f' : X →. Y, total f' = h → f' = f := by
  let f : X →. Y := fun x => ⟨h (some x) ≠ none, fun d => (h (some x)).get
    (Option.isSome_iff_ne_none.mpr d)⟩
  refine ⟨f, (total_eq_iff f h base).mpr fun x => ⟨Iff.rfl, fun d => Option.some_get _⟩,
    fun f' hf' => ?_⟩
  have H := (total_eq_iff f' h base).mp hf'
  funext x
  refine Part.ext' (H x).1 fun d d' => Option.some_injective _ ?_
  exact ((H x).2 d).trans (Option.some_get _).symm

instance : P.{u}.Full where
  map_surjective {X Y} h := by
    obtain ⟨f, hf, -⟩ := exactly_one (X := X) (Y := Y) h.toFun h.map_point
    exact ⟨f, Pointed.Hom.ext hf⟩

instance : P.{u}.Faithful where
  map_injective {X Y} f f' e := by
    obtain ⟨g, -, only⟩ := exactly_one (X := X) (Y := Y) (total f') rfl
    exact (only f (congrArg Pointed.Hom.toFun e)).trans (only f' rfl).symm

/-! ### Step 3: every pointed set is reached -/

/-- Send the new element to `a` and every other element to itself. -/
def fill (A : Pointed.{u}) : Option {x : A.X // x ≠ A.point} → A.X
  | none => A.point
  | some x => x.1

theorem fill_bijective (A : Pointed.{u}) : Function.Bijective (fill A) := by
  constructor
  · rintro (_ | x) (_ | y) e
    · rfl
    · exact (y.2 e.symm).elim
    · exact (x.2 e).elim
    · exact congrArg some (Subtype.ext e)
  · intro x
    by_cases h : x = A.point
    · exact ⟨none, h.symm⟩
    · exact ⟨some ⟨x, h⟩, rfl⟩

/-- `P(A ∖ {a})` is isomorphic to `(A, a)`. -/
noncomputable def reached (A : Pointed.{u}) :
    P.obj (PartialFun.of {x : A.X // x ≠ A.point}) ≅ A :=
  Pointed.Iso.mk (Equiv.ofBijective (fill A) (fill_bijective A)) rfl

instance : P.{u}.EssSurj where
  mem_essImage A := ⟨_, ⟨reached A⟩⟩

/-! ### Step 4: initial and terminal objects -/

/-- The arrow that sends everything to the base point. -/
def toBase (A B : Pointed.{u}) : A ⟶ B := Pointed.Hom.mk (fun _ => B.point) rfl

/-- With one element: exactly one arrow to every pointed set. -/
theorem point_initial {A : Pointed.{u}} (one : ∀ x : A.X, x = A.point) : Initial A :=
  fun B => ⟨toBase A B, fun g => Pointed.Hom.ext (funext fun x => by
    rw [one x]; exact g.map_point)⟩

/-- With one element: exactly one arrow from every pointed set. -/
theorem point_terminal {A : Pointed.{u}} (one : ∀ x : A.X, x = A.point) : Terminal A :=
  fun B => ⟨toBase B A, fun g => Pointed.Hom.ext (funext fun x => one (g.toFun x))⟩

/-- A pointed set with two elements. -/
def two : Pointed.{u} := ⟨ULift Bool, ⟨false⟩⟩

open Classical in
/-- With another element: two arrows to a pointed set with two elements. -/
theorem two_arrows_to_two {A : Pointed.{u}} {b : A.X} (hb : b ≠ A.point) :
    ∃ g h : A ⟶ two, g ≠ h := by
  refine ⟨Pointed.Hom.mk (fun x => (⟨decide (x ≠ A.point)⟩ : ULift Bool)) ?_, toBase A two, ?_⟩
  · simp [two]
  · intro e
    have h := congrFun (congrArg Pointed.Hom.toFun e) b
    have h' : decide (b ≠ A.point) = false := congrArg ULift.down h
    exact of_decide_eq_false h' hb

/-- With another element: two arrows to itself. -/
theorem two_arrows_to_self {A : Pointed.{u}} {b : A.X} (hb : b ≠ A.point) :
    𝟙 A ≠ toBase A A :=
  fun e => hb (congrFun (congrArg Pointed.Hom.toFun e) b)

theorem pointed_initial_iff (A : Pointed.{u}) : Initial A ↔ ∀ x : A.X, x = A.point := by
  refine ⟨fun hA b => ?_, point_initial⟩
  by_contra hb
  obtain ⟨g, h, ne⟩ := two_arrows_to_two hb
  obtain ⟨f, hf⟩ := hA two
  exact ne ((hf g).trans (hf h).symm)

theorem pointed_terminal_iff (A : Pointed.{u}) : Terminal A ↔ ∀ x : A.X, x = A.point := by
  refine ⟨fun hA b => ?_, point_terminal⟩
  by_contra hb
  obtain ⟨f, hf⟩ := hA A
  exact two_arrows_to_self hb ((hf _).trans (hf _).symm)

/-- `P(X)` has only one element exactly if `X` is empty. -/
theorem one_iff_empty (X : PartialFun.{u}) :
    (∀ o : (P.obj X).X, o = (P.obj X).point) ↔ IsEmpty X := by
  constructor
  · exact fun h => ⟨fun x => Option.some_ne_none x (h (some x))⟩
  · rintro h (_ | x)
    · rfl
    · exact (h.false x).elim

/-- `x.cat.natural.partial.solution`. (a) `P`, with `P(X) = X ∪ {∗}` and the stated values on
arrows, is an equivalence. (b) The initial objects of the category of sets and partial functions,
and the terminal ones, are exactly the empty sets. -/
theorem partial_functions :
    ((∀ X : PartialFun.{u}, P.obj X = ⟨Option X, none⟩) ∧
      (∀ (X Y : PartialFun.{u}) (f : X ⟶ Y),
        (P.map f).toFun none = none ∧
        ∀ x : X, (∀ h : ((f : X →. Y) x).Dom,
            (P.map f).toFun (some x) = some (((f : X →. Y) x).get h)) ∧
          (¬ ((f : X →. Y) x).Dom → (P.map f).toFun (some x) = none)) ∧
      P.{u}.IsEquivalence) ∧
    (∀ X : PartialFun.{u}, Initial X ↔ IsEmpty X) ∧
    ∀ X : PartialFun.{u}, Terminal X ↔ IsEmpty X := by
  have equivalence : P.{u}.IsEquivalence := {}
  refine ⟨⟨fun _ => rfl, fun X Y f => ⟨rfl, fun x => ⟨total_defined f x, total_undefined f x⟩⟩,
    equivalence⟩, fun X => ?_, fun X => ?_⟩
  · exact (initial_iff P X).trans ((pointed_initial_iff _).trans (one_iff_empty X))
  · exact (terminal_iff P X).trans ((pointed_terminal_iff _).trans (one_iff_empty X))

end Arche.Lessons.First.W3Natural.Partial

import Arche.Lessons.Actions.TwoPointAction
import Arche.Lessons.Category.RoundTrips
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-! M024. One table of values, with and without a law on the inputs. -/
namespace Arche.Forget
open CategoryTheory TwoPointAction
universe u

abbrev U := forget GrpCat.{u}

/-- Both arrow types at fixed ends live in the carrier universe. -/
def tables (G H : GrpCat.{u}) : Type u := (G ⟶ H) → (U.obj G ⟶ U.obj H)
def read (G H : GrpCat.{u}) : tables G H := U.map

theorem laws {G H K : GrpCat.{u}} (f : G ⟶ H) (g : H ⟶ K) :
    U.map (𝟙 G) = 𝟙 (U.obj G) ∧ U.map (f ≫ g) = U.map f ≫ U.map g ∧
    ∀ x : G, U.map (𝟙 G) x = x ∧ U.map (f ≫ g) x = g (f x) :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem faithful : U.{u}.Faithful := by
  constructor
  intro G H f g eq
  exact GrpCat.ext fun x => ConcreteCategory.congr_hom eq x

/-- The same two labels at any carrier level. -/
abbrev S := GrpCat.of (ULift.{u} Switch)
def p : S.{u} := ULift.up press
def swap : U.obj S.{u} ⟶ U.obj S.{u} :=
  TypeCat.ofHom (fun x : S => ULift.up (MulAction.toPermHom Switch Switch press x.down))

theorem switch :
    swap.{u} 1 = p ∧ swap.{u} p = 1 ∧ (∀ x : S.{u}, swap (swap x) = x) ∧
    swap.{u} (1 * 1) = p ∧ swap.{u} 1 * swap.{u} 1 = 1 ∧
    ¬ ∃ f : S.{u} ⟶ S.{u}, U.map f = swap := by
  obtain ⟨states, ne, twice, _, off, lit, _, _⟩ := toggle
  have a : swap.{u} 1 = p := congrArg ULift.up off
  have b : swap.{u} p = 1 := congrArg ULift.up lit
  have undo (x : S.{u}) : swap (swap x) = x := by
    rcases states x.down with e | e
    · have h : x = 1 := congrArg ULift.up e
      rw [h, a, b]
    · have h : x = p := congrArg ULift.up e
      rw [h, b, a]
  have first : swap.{u} (1 * 1) = p := by rw [one_mul, a]
  have second : swap.{u} 1 * swap.{u} 1 = 1 := by
    rw [a]
    exact congrArg ULift.up twice
  refine ⟨a, b, undo, first, second, ?_⟩
  rintro ⟨f, eq⟩
  have h : swap.{u} (1 * 1) = swap 1 * swap 1 := by
    rw [← eq]
    exact f.hom.map_mul _ _
  exact ne (congrArg ULift.down (first.symm.trans (h.trans second)))

theorem missing : ¬ U.{u}.Full := by
  intro full
  exact switch.{u}.2.2.2.2.2 (full.map_surjective (X := S) (Y := S) swap)

/-- Part 1 of the older identity, inverse and powers argument, isolated so
that the comma calculation needs no prior theory of powers. -/
theorem idle {G H : Type u} [Group G] [Group H] (f : G → H)
    (mul : ∀ a b, f (a * b) = f a * f b) : f 1 = 1 := by
  have square : f 1 = f 1 * f 1 := (congrArg f (one_mul 1).symm).trans (mul 1 1)
  exact (mul_left_cancel ((mul_one _).trans square)).symm

/-- Keep precisely the function on the ticket. -/
theorem liftBack {G H : GrpCat.{u}} (f : G ⟶ H) (r : H → G)
    (back : ∀ a, r (f a) = a) (out : ∀ x, f (r x) = x) :
    ∃ g : H ⟶ G, (∀ x, g x = r x) ∧ f ≫ g = 𝟙 G ∧ g ≫ f = 𝟙 H := by
  have product := RoundTrips.inverseRule f r f.hom.map_mul back out
  have unit : r 1 = 1 := (congrArg r (idle f f.hom.map_mul).symm).trans (back 1)
  let g : H ⟶ G := GrpCat.ofHom { toFun := r, map_one' := unit, map_mul' := product }
  exact ⟨g, fun _ => rfl, GrpCat.ext back, GrpCat.ext out⟩

theorem ticket {G H : GrpCat.{u}} (f : G ⟶ H) (h : Function.Bijective f) :
    ∃ g : H ⟶ G, f ≫ g = 𝟙 G ∧ g ≫ f = 𝟙 H := by
  choose r out using h.2
  have back (a : G) : r (f a) = a := h.1 (out _)
  obtain ⟨g, _, eq⟩ := liftBack f r back out
  exact ⟨g, eq⟩

theorem conservative : U.{u}.ReflectsIsomorphisms := by
  constructor
  intro G H f iso
  obtain ⟨r, l, d⟩ := iso.out
  obtain ⟨g, _, eq⟩ := liftBack f (fun x => r x)
    (fun x => ConcreteCategory.congr_hom l x) (fun x => ConcreteCategory.congr_hom d x)
  exact ⟨g, eq⟩

def reset : S.{u} ⟶ S.{u} :=
  GrpCat.ofHom { toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => (one_mul _).symm }

abbrev diagram := ComposableArrows.mk₂ reset.{u} reset.{u}

/-- The non-degenerate arrows of the Fin 3 diagram and both Set paths. -/
theorem paths : diagram.{u}.map' 0 1 = reset ∧ diagram.{u}.map' 1 2 = reset ∧
    diagram.{u}.map' 0 2 = reset ∧
    ∀ x : S.{u}, U.map reset x = 1 ∧ U.map reset (U.map reset x) = 1 :=
  ⟨rfl, rfl, GrpCat.ext fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- Hom from a fixed set, applied to functions on its right. -/
abbrev probe (X : Type u) := coyoneda.obj (Opposite.op X)

theorem post {X Y Z W : Type u} (m : X ⟶ Y) (k : Y ⟶ Z) (l : Z ⟶ W) :
    (probe X).map (𝟙 Y) m = m ∧ (probe X).map k m = m ≫ k ∧
    (probe X).map (k ≫ l) m = (probe X).map l ((probe X).map k m) ∧
    ∀ t : X, TypeCat.Hom.hom (X := X) (Y := W) ((probe X).map (k ≫ l) m) t = l (k (m t)) :=
  ⟨rfl, rfl, rfl, fun _ => rfl⟩

abbrev X : Type u := PUnit
def mark (a : S.{u}) : X ⟶ U.obj S.{u} := TypeCat.ofHom fun _ => a
/-- StructuredArrow uses the comma category with the singleton as its fixed end. -/
def point (a : S.{u}) : StructuredArrow X U :=
  StructuredArrow.mk (T := U) (Y := S) (mark a)
abbrev E := point (1 : S.{u})
abbrev P := point p.{u}

def send (a : S.{u}) : point a ⟶ E :=
  StructuredArrow.homMk reset rfl

theorem marked (a : S.{u}) :
    (probe X).map (U.map reset) (mark a) = mark 1 ∧
    (send a).right = reset ∧ send a ≫ send 1 = send a ∧
    (𝟙 E.{u} : E ⟶ E).right = 𝟙 S ∧ (𝟙 P.{u} : P ⟶ P).right = 𝟙 S :=
  ⟨rfl, rfl, StructuredArrow.hom_ext _ _ (GrpCat.ext fun _ => rfl), rfl, rfl⟩

theorem different : p.{u} ≠ 1 :=
  fun eq => toggle.2.1 (congrArg ULift.down eq)

theorem labels (x : S.{u}) : x = 1 ∨ x = p := by
  rcases toggle.1 x.down with e | e
  · exact Or.inl (congrArg ULift.up e)
  · exact Or.inr (congrArg ULift.up e)

/-- The only two marks and the only two group endomorphisms. -/
theorem marks (m : X ⟶ U.obj S.{u}) : m = mark 1 ∨ m = mark p := by
  have eq : m = mark (m PUnit.unit) :=
    ConcreteCategory.hom_ext _ _ fun t => by cases t; rfl
  rw [eq]
  rcases labels (m PUnit.unit) with h | h
  · exact .inl (congrArg mark h)
  · exact .inr (congrArg mark h)

theorem choices (f : S.{u} ⟶ S) : f = 𝟙 S ∨ f = reset := by
  have atE : f 1 = 1 := idle f f.hom.map_mul
  rcases labels (f p) with h | h
  · right
    apply GrpCat.ext
    intro x
    rcases labels x with rfl | rfl
    · exact atE
    · exact h
  · left
    apply GrpCat.ext
    intro x
    rcases labels x with rfl | rfl
    · exact atE
    · exact h

theorem carries {a b : S.{u}} (f : point a ⟶ point b) : f.right a = b :=
  ConcreteCategory.congr_hom (StructuredArrow.w f) PUnit.unit

/-- Read the four entries of the comma table by testing the selected value. -/
theorem routes : E.{u} ≠ P ∧ IsEmpty (E.{u} ⟶ P) ∧
    (∀ f : P.{u} ⟶ E, f = send p) ∧ (∀ f : P.{u} ⟶ P, f = 𝟙 P) ∧
    (send (1 : S.{u}) ≠ 𝟙 E) ∧ (∀ f : E.{u} ⟶ E, f = 𝟙 E ∨ f = send 1) := by
  have none : IsEmpty (E.{u} ⟶ P) := by
    refine ⟨fun f => different ?_⟩
    exact (carries f).symm.trans (idle f.right f.right.hom.map_mul)
  refine ⟨fun eq => none.false (eq ▸ (𝟙 E : E ⟶ E)), none, ?_, ?_, ?_, ?_⟩
  · intro f
    rcases choices f.right with h | h
    · exact (different ((ConcreteCategory.congr_hom h p).symm.trans (carries f))).elim
    · exact StructuredArrow.hom_ext _ _ h
  · intro f
    rcases choices f.right with h | h
    · exact StructuredArrow.hom_ext _ _ h
    · exact (different ((carries f).symm.trans (ConcreteCategory.congr_hom h p))).elim
  · intro h
    have eq : reset.{u} = 𝟙 S := congrArg (fun f : E ⟶ E => f.right) h
    exact different (ConcreteCategory.congr_hom eq.symm p)
  · intro f
    exact (choices f.right).imp (StructuredArrow.hom_ext _ _) (StructuredArrow.hom_ext _ _)

/-- The tick maps j and k need no compatibility with the products. -/
theorem clock {G H : GrpCat.{u}} (f : G ⟶ H) (a : G) (b : H) (j : G → G) (k : H → H)
    (h : Function.Bijective f) (s : f a = b) (t : ∀ x, f (j x) = k (f x)) :
    ∃ g : H ⟶ G, f ≫ g = 𝟙 G ∧ g ≫ f = 𝟙 H ∧ g b = a ∧ ∀ y, g (k y) = j (g y) := by
  obtain ⟨g, back, out⟩ := ticket f h
  have gf (x : G) : g (f x) = x := ConcreteCategory.congr_hom back x
  have fg (y : H) : f (g y) = y := ConcreteCategory.congr_hom out y
  refine ⟨g, back, out, (congrArg g s.symm).trans (gf a), fun y => ?_⟩
  calc
    g (k y) = g (k (f (g y))) := congrArg g (congrArg k (fg y).symm)
    _ = g (f (j (g y))) := congrArg g (t (g y)).symm
    _ = j (g y) := gf _

def translates (a b : S.{u}) (g : U.obj S.{u} ⟶ U.obj S.{u}) : Prop :=
  g a = b ∧ ∀ x, g (swap x) = swap (g x)

theorem phase : translates 1 p swap.{u} ∧ translates p 1 swap.{u} ∧
    (∀ x : S.{u}, swap (swap x) = x) ∧ ¬ ∃ f : S.{u} ⟶ S, translates 1 p (U.map f) := by
  obtain ⟨a, b, undo, _⟩ := switch.{u}
  refine ⟨⟨a, fun _ => rfl⟩, ⟨b, fun _ => rfl⟩, undo, ?_⟩
  rintro ⟨f, s, _⟩
  exact different (s.symm.trans (idle f f.hom.map_mul))

end Arche.Forget

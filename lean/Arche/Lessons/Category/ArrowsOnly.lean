import Arche.Lessons.Category.IsomorphismRules

/-!
Certificates for cat.iso.arrows-only and cat.iso.arrows-only-equivalent (ticket 476).
The rule that gives some pairs a composite is the relation `Comp f g h`, read "`g ∘ f` is defined
and equals `h`". The field `single` says that a pair has at most one composite.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.ArrowsOnly

open CategoryTheory IsomorphismRules

universe u v w

/-- A collection of arrows with a composite for some of the ordered pairs. -/
@[ext] structure Partial (M : Type w) where
  Comp : M → M → M → Prop
  single : ∀ {f g h h' : M}, Comp f g h → Comp f g h' → h = h'

namespace Partial
variable {M : Type w} (P : Partial M)

/-- `g ∘ f` is defined. -/
def Defined (f g : M) : Prop := ∃ h, P.Comp f g h

/-- `u ∘ f = f` and `g ∘ u = g` whenever these composites are defined. -/
def IsUnit (u : M) : Prop :=
  (∀ f x, P.Comp f u x → x = f) ∧ (∀ g x, P.Comp u g x → x = g)

end Partial

/-- cat.iso.arrows-only: the conditions (M1), in two equivalences, (M2) and (M3). -/
structure Laws {M : Type w} (P : Partial M) : Prop where
  inner : ∀ f g h, (P.Defined f g ∧ P.Defined g h) ↔ ∃ x, P.Comp f g x ∧ P.Defined x h
  outer : ∀ f g h, (P.Defined f g ∧ P.Defined g h) ↔ ∃ y, P.Comp g h y ∧ P.Defined f y
  assoc : ∀ {f g h x y k k'}, P.Comp f g x → P.Comp g h y → P.Comp x h k → P.Comp f y k' → k = k'
  units : ∀ f, ∃ u v, P.IsUnit u ∧ P.IsUnit v ∧ P.Defined u f ∧ P.Defined f v

/-! ### Part 1: forget the objects -/

section Forget
variable (C : Type u) [Category.{v} C]

/-- `IsComp f g h`: the target of `f` is the source of `g`, and `h` is the composite. -/
inductive IsComp {C : Type u} [Category.{v} C] : Arr C → Arr C → Arr C → Prop
  | mk {A B D : C} (f : A ⟶ B) (g : B ⟶ D) : IsComp ⟨A, B, f⟩ ⟨B, D, g⟩ ⟨A, D, f ≫ g⟩

theorem IsComp.ends {C : Type u} [Category.{v} C] {f g h : Arr C} (c : IsComp f g h) :
    f.tar = g.src ∧ h.src = f.src ∧ h.tar = g.tar := by
  cases c
  exact ⟨rfl, rfl, rfl⟩

theorem IsComp.single {C : Type u} [Category.{v} C] {f g h h' : Arr C}
    (c : IsComp f g h) (c' : IsComp f g h') : h = h' := by
  cases c
  cases c'
  rfl

theorem IsComp.exists {C : Type u} [Category.{v} C] {f g : Arr C} (e : f.tar = g.src) :
    ∃ h, IsComp f g h := by
  obtain ⟨A, B, f⟩ := f
  obtain ⟨B', D, g⟩ := g
  cases e
  exact ⟨_, .mk f g⟩

/-- The arrows of a category with their composites. -/
def arr : Partial (Arr C) := ⟨IsComp, IsComp.single⟩

variable {C}

theorem defined_iff (f g : Arr C) : (arr C).Defined f g ↔ f.tar = g.src :=
  ⟨fun ⟨_, c⟩ => c.ends.1, IsComp.exists⟩

theorem oneIsUnit (A : C) : (arr C).IsUnit (Arr.one A) := by
  constructor
  · intro f x c
    cases c
    exact congrArg (Arr.mk _ _) (Category.comp_id _)
  · intro g x c
    cases c
    exact congrArg (Arr.mk _ _) (Category.id_comp _)

/-- Read the composite of a unit with an identity arrow in two ways. -/
theorem unitIsOne {e : Arr C} (h : (arr C).IsUnit e) : e = Arr.one e.src := by
  have composed : (arr C).Comp (Arr.one e.src) e e := by
    obtain ⟨A, B, e⟩ := e
    have c := IsComp.mk (𝟙 A) e
    rw [Category.id_comp] at c
    exact c
  exact h.1 _ _ composed

/-- cat.iso.arrows-only-equivalent.proof, step 1 (forget). -/
theorem forget : Laws (arr C) ∧ ∀ e, (arr C).IsUnit e ↔ ∃ A : C, e = Arr.one A := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun e => ⟨fun h => ⟨_, unitIsOne h⟩, ?_⟩⟩
  · intro f g h
    simp only [defined_iff]
    constructor
    · rintro ⟨fg, gh⟩
      obtain ⟨x, c⟩ := IsComp.exists fg
      exact ⟨x, c, c.ends.2.2.trans gh⟩
    · rintro ⟨x, c, xh⟩
      exact ⟨c.ends.1, c.ends.2.2.symm.trans xh⟩
  · intro f g h
    simp only [defined_iff]
    constructor
    · rintro ⟨fg, gh⟩
      obtain ⟨y, c⟩ := IsComp.exists gh
      exact ⟨y, c, fg.trans c.ends.2.1.symm⟩
    · rintro ⟨y, c, fy⟩
      exact ⟨fy.trans c.ends.2.1, c.ends.1⟩
  · intro f g h x y k k' c d a b
    cases c
    cases d
    cases a
    cases b
    exact congrArg (Arr.mk _ _) (Category.assoc _ _ _)
  · intro f
    exact ⟨Arr.one f.src, Arr.one f.tar, oneIsUnit _, oneIsUnit _,
      (defined_iff _ _).mpr rfl, (defined_iff _ _).mpr rfl⟩
  · rintro ⟨A, rfl⟩
    exact oneIsUnit A

end Forget

/-! ### Part 2: recover the objects -/

section Recover
variable {M : Type w} {P : Partial M} (L : Laws P)
include L

omit L in
theorem unitRight {u f : M} (hu : P.IsUnit u) (d : P.Defined u f) : P.Comp u f f := by
  obtain ⟨x, c⟩ := d
  exact hu.2 _ _ c ▸ c

omit L in
theorem unitLeft {v f : M} (hv : P.IsUnit v) (d : P.Defined f v) : P.Comp f v f := by
  obtain ⟨x, c⟩ := d
  exact hv.1 _ _ c ▸ c

/-- cat.iso.arrows-only-equivalent.proof, step 2 (unique). Compare two units on one side. -/
theorem uniqueSource {u u' f : M} (hu : P.IsUnit u) (hu' : P.IsUnit u')
    (d : P.Defined u f) (d' : P.Defined u' f) : u = u' := by
  -- `(f ∘ u) ∘ u' = f ∘ u'` is defined, so `u ∘ u'` is.
  have both : P.Defined u' u := ((L.outer u' u f).mpr ⟨f, unitRight hu d, d'⟩).1
  obtain ⟨x, c⟩ := both
  exact (hu'.2 _ _ c).symm.trans (hu.1 _ _ c)

theorem uniqueTarget {v v' f : M} (hv : P.IsUnit v) (hv' : P.IsUnit v')
    (d : P.Defined f v) (d' : P.Defined f v') : v = v' := by
  have both : P.Defined v v' := ((L.inner f v v').mpr ⟨f, unitLeft hv d, d'⟩).2
  obtain ⟨x, c⟩ := both
  exact (hv'.1 _ _ c).symm.trans (hv.2 _ _ c)

/-- Exactly one unit on each side. -/
theorem unique (f : M) :
    (∃! u, P.IsUnit u ∧ P.Defined u f) ∧ (∃! v, P.IsUnit v ∧ P.Defined f v) := by
  obtain ⟨u, v, hu, hv, du, dv⟩ := L.units f
  exact ⟨⟨u, ⟨hu, du⟩, fun _ h => uniqueSource L h.1 hu h.2 du⟩,
    ⟨v, ⟨hv, dv⟩, fun _ h => uniqueTarget L h.1 hv h.2 dv⟩⟩

/-- cat.iso.arrows-only-equivalent.proof, step 3 (self). A unit belongs to itself. -/
theorem selfUnit {u : M} (hu : P.IsUnit u) : P.Comp u u u := by
  obtain ⟨v, _, hv, _, d, _⟩ := L.units u
  obtain ⟨x, c⟩ := d
  have same : v = u := (hu.1 _ _ c).symm.trans (hv.2 _ _ c)
  subst same
  exact unitRight hu ⟨x, c⟩

/-- cat.iso.arrows-only-equivalent.proof, step 4 (matching). -/
theorem matching {f g s t : M} (hs : P.IsUnit s) (ht : P.IsUnit t)
    (ds : P.Defined s g) (dt : P.Defined f t) : P.Defined f g ↔ s = t := by
  constructor
  · intro d
    -- `g ∘ (t ∘ f)` is defined, so `g ∘ t` is, and `t` is the unit at the source of `g`.
    have dg : P.Defined t g := ((L.inner f t g).mpr ⟨f, unitLeft ht dt, d⟩).2
    exact uniqueSource L hs ht ds dg
  · rintro rfl
    obtain ⟨x, c, d⟩ := (L.inner f s g).mp ⟨dt, ds⟩
    exact L.units f |>.elim fun _ _ => (hs.1 _ _ c) ▸ d

/-- cat.iso.arrows-only-equivalent.proof, step 5 (ends). -/
theorem ends {f g x s t : M} (c : P.Comp f g x) (ds : P.Defined s f) (dt : P.Defined g t) :
    P.Defined s x ∧ P.Defined x t := by
  obtain ⟨y, cy, d⟩ := (L.outer s f g).mp ⟨ds, x, c⟩
  obtain ⟨z, cz, e⟩ := (L.inner f g t).mp ⟨⟨x, c⟩, dt⟩
  exact ⟨P.single cy c ▸ d, P.single cz c ▸ e⟩

omit L in
/-- The units are the objects. -/
def Obj (_ : Laws P) : Type w := {u : M // P.IsUnit u}

/-- An arrow from `A` to `B` is an `f` with `s(f) = A` and `t(f) = B`. -/
def Hom (A B : Obj L) : Type w := {f : M // P.Defined A.1 f ∧ P.Defined f B.1}

/-- `Cat(M)`: the arrow-only category with its units as objects. -/
noncomputable instance cat : Category.{w} (Obj L) where
  Hom := Hom L
  id A := ⟨A.1, ⟨_, selfUnit L A.2⟩, ⟨_, selfUnit L A.2⟩⟩
  comp {_ B _} f g :=
    let d := (matching L B.2 B.2 g.2.1 f.2.2).mpr rfl
    ⟨d.choose, ends L d.choose_spec f.2.1 g.2.2⟩
  id_comp {A _} _ := Subtype.ext (A.2.2 _ _ (Exists.choose_spec _))
  comp_id {_ B} _ := Subtype.ext (B.2.1 _ _ (Exists.choose_spec _))
  assoc _ _ _ := Subtype.ext
    (L.assoc (Exists.choose_spec _) (Exists.choose_spec _) (Exists.choose_spec _)
      (Exists.choose_spec _))

/-- The composite in `Cat(M)` is the composite of `M`. -/
theorem compIsComp {A B D : Obj L} (f : A ⟶ B) (g : B ⟶ D) : P.Comp f.1 g.1 (f ≫ g).1 :=
  Exists.choose_spec ((matching L B.2 B.2 g.2.1 f.2.2).mpr rfl)

/-- Parts 1 and 2 of cat.iso.arrows-only-equivalent.proof, as a statement about `M`. -/
theorem recover :
    (∀ f : M, (∃! u, P.IsUnit u ∧ P.Defined u f) ∧ (∃! v, P.IsUnit v ∧ P.Defined f v)) ∧
    (∀ f g s t : M, P.IsUnit s → P.IsUnit t → P.Defined s g → P.Defined f t →
      (P.Defined f g ↔ s = t)) ∧
    (∀ u, P.IsUnit u → P.Comp u u u) ∧
    (∀ A : Obj L, (𝟙 A : A ⟶ A).1 = A.1) ∧
    (∀ {A B D : Obj L} (f : A ⟶ B) (g : B ⟶ D), P.Comp f.1 g.1 (f ≫ g).1) :=
  ⟨unique L, fun _ _ _ _ => matching L, fun _ => selfUnit L, fun _ => rfl, compIsComp L⟩

/-! ### Part 3: the two steps undo each other -/

/-- The arrow of `Cat(M)` given by an arrow of `M`, with the ends that step 2 provides. -/
noncomputable def toArr (f : M) : Arr (Obj L) :=
  ⟨⟨(unique L f).1.choose, (unique L f).1.choose_spec.1.1⟩,
    ⟨(unique L f).2.choose, (unique L f).2.choose_spec.1.1⟩,
    ⟨f, (unique L f).1.choose_spec.1.2, (unique L f).2.choose_spec.1.2⟩⟩

theorem toArr_hom (e : Arr (Obj L)) : toArr L e.hom.1 = e := by
  obtain ⟨A, B, f⟩ := e
  have hA := uniqueSource L (toArr L f.1).src.2 A.2 (toArr L f.1).hom.2.1 f.2.1
  have hB := uniqueTarget L (toArr L f.1).tar.2 B.2 (toArr L f.1).hom.2.2 f.2.2
  have keep : (toArr L f.1).hom.1 = f.1 := rfl
  generalize toArr L f.1 = e at hA hB keep
  obtain ⟨A', B', f'⟩ := e
  obtain rfl : A' = A := Subtype.ext hA
  obtain rfl : B' = B := Subtype.ext hB
  exact congrArg (Arr.mk _ _) (Subtype.ext keep)

/-- The arrows of `Cat(M)` are those of `M`. -/
noncomputable def sameArrows : M ≃ Arr (Obj L) where
  toFun := toArr L
  invFun e := e.hom.1
  left_inv _ := rfl
  right_inv := toArr_hom L

/-- The composites of `Arr(Cat(M))` are those of `M`. -/
theorem sameComposites (f g h : M) :
    P.Comp f g h ↔ (arr (Obj L)).Comp (toArr L f) (toArr L g) (toArr L h) := by
  constructor
  · intro c
    have meet : (toArr L f).tar = (toArr L g).src := Subtype.ext
      ((matching L (toArr L g).src.2 (toArr L f).tar.2 (toArr L g).hom.2.1
        (toArr L f).hom.2.2).mp ⟨h, c⟩).symm
    obtain ⟨x, d⟩ := IsComp.exists meet
    have value : P.Comp f g x.hom.1 := by
      have general : ∀ {a b x : Arr (Obj L)}, IsComp a b x →
          P.Comp a.hom.1 b.hom.1 x.hom.1 := by
        intro a b x d
        cases d
        exact compIsComp L _ _
      exact general d
    have same : x = toArr L h := by rw [P.single c value, toArr_hom]
    exact same ▸ d
  · intro d
    have general : ∀ {a b x : Arr (Obj L)}, IsComp a b x →
        P.Comp a.hom.1 b.hom.1 x.hom.1 := by
      intro a b x d
      cases d
      exact compIsComp L _ _
    exact general d

end Recover

section Return
variable (C : Type u) [Category.{v} C]

/-- The object `1_A` of `Cat(Arr(C))`. -/
def backObj (A : C) : Obj (forget (C := C)).1 := ⟨Arr.one A, oneIsUnit A⟩

/-- The arrow `f` of `Cat(Arr(C))`, from `1_A` to `1_B`. -/
def backMap {A B : C} (f : A ⟶ B) : backObj C A ⟶ backObj C B :=
  ⟨⟨A, B, f⟩, (defined_iff _ _).mpr rfl, (defined_iff _ _).mpr rfl⟩

/-- `A ↦ 1_A` and `f ↦ f`, from `C` to `Cat(Arr(C))`. -/
def back : C ⥤ Obj (forget (C := C)).1 where
  obj := backObj C
  map := backMap C
  map_id _ := rfl
  map_comp f g := Subtype.ext ((arr C).single (IsComp.mk f g)
    (compIsComp (forget (C := C)).1 (backMap C f) (backMap C g)))

/-- One to one and onto, for objects and for arrows. -/
theorem backBijective : Function.Bijective (back C).obj ∧
    ∀ A B : C, Function.Bijective (fun f : A ⟶ B => (back C).map f) := by
  refine ⟨⟨fun A B h => differentIdentities (congrArg Subtype.val h), ?_⟩, fun A B => ⟨?_, ?_⟩⟩
  · rintro ⟨e, he⟩
    exact ⟨e.src, Subtype.ext (unitIsOne he).symm⟩
  · intro f g h
    have same : (⟨A, B, f⟩ : Arr C) = ⟨A, B, g⟩ := congrArg Subtype.val h
    cases same
    rfl
  · rintro ⟨⟨A', B', f⟩, hs, ht⟩
    have es : A = A' := (defined_iff _ _).mp hs
    have et : B' = B := (defined_iff _ _).mp ht
    subst es
    subst et
    exact ⟨f, rfl⟩

/-- cat.iso.arrows-only-equivalent, its three parts. -/
theorem arrowsOnlyEquivalent :
    (Laws (arr C) ∧ (∀ f g : Arr C, (arr C).Defined f g ↔ f.tar = g.src) ∧
      ∀ e, (arr C).IsUnit e ↔ ∃ A : C, e = Arr.one A) ∧
    (∀ {M : Type w} {P : Partial M} (L : Laws P),
      (∀ f : M, (∃! u, P.IsUnit u ∧ P.Defined u f) ∧ (∃! v, P.IsUnit v ∧ P.Defined f v)) ∧
      (∀ f g s t : M, P.IsUnit s → P.IsUnit t → P.Defined s g → P.Defined f t →
        (P.Defined f g ↔ s = t)) ∧
      (∀ A : Obj L, (𝟙 A : A ⟶ A).1 = A.1) ∧
      (∀ {A B D : Obj L} (f : A ⟶ B) (g : B ⟶ D), P.Comp f.1 g.1 (f ≫ g).1) ∧
      ∃ e : M ≃ Arr (Obj L), (∀ f, (e f).hom.1 = f) ∧
        ∀ f g h, P.Comp f g h ↔ (arr (Obj L)).Comp (e f) (e g) (e h)) ∧
    ∃ F : C ⥤ Obj (forget (C := C)).1,
      (∀ A, (F.obj A).1 = Arr.one A) ∧ (∀ {A B : C} (f : A ⟶ B), (F.map f).1 = ⟨A, B, f⟩) ∧
      Function.Bijective F.obj ∧ ∀ A B : C, Function.Bijective (fun f : A ⟶ B => F.map f) :=
  ⟨⟨forget.1, defined_iff, forget.2⟩,
    fun L => ⟨(recover L).1, (recover L).2.1, (recover L).2.2.2.1, (recover L).2.2.2.2,
      sameArrows L, fun _ => rfl, sameComposites L⟩,
    back C, fun _ => rfl, fun _ => rfl, backBijective C⟩

end Return

/-! ### The smallest useful example -/

/-- The table of cat.iso.arrows-only: 0, 1, 2 are the arrows a, b, f. -/
def table : Fin 3 → Fin 3 → Option (Fin 3) := fun
  | 0, 0 => some 0
  | 1, 1 => some 1
  | 0, 2 => some 2
  | 2, 1 => some 2
  | _, _ => none

/-- Exactly four composites are defined. -/
def small : Partial (Fin 3) :=
  ⟨fun f g h => table f g = some h, fun c d => Option.some.inj (c.symm.trans d)⟩

/-- cat.iso.arrows-only, the example. The table is finite, and the checks are calculations. -/
theorem smallExample : Laws small ∧ small.IsUnit 0 ∧ small.IsUnit 1 ∧ ¬ small.IsUnit 2 ∧
    small.Comp 0 2 2 ∧ small.Comp 2 1 2 := by
  have law : ∀ f g h x y k k' : Fin 3, table f g = some x → table g h = some y →
      table x h = some k → table f y = some k' → k = k' := by decide
  refine ⟨⟨?_, ?_, fun {f g h x y k k'} => law f g h x y k k', ?_⟩, ?_, ?_, ?_, rfl, rfl⟩
  all_goals
    simp only [Partial.Defined, Partial.IsUnit, small]
    decide

end Arche.Lessons.Category.ArrowsOnly

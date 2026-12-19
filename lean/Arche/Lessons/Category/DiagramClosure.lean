import Arche.Lessons.Category.BuildCategories
import Arche.Lessons.Category.FamiliarLimits
import Arche.Lessons.Category.FamilyProducts

/-!
Small diagrams, and the closure of a diagram (issue 510). In Lean, `f ≫ g` is the prose `g ∘ f`.
Diagrams with the same indices and objects are compared. So a diagram is given here by its family `X`
of objects and by its edges, `Edges X`. Every diagram of `Universal` has this form (`everyDiagram`).
Paths are defined here. Mathlib's paths, free categories and limits are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.DiagramClosure

open CategoryTheory Opposite Arche.Lessons.Category.Universal IsomorphismRules BuildCategories
open LimitCones FamiliarLimits

universe v u w t t' s

/-! ### Diagrams on a given family of objects -/

section

variable {C : Type u} [Category.{v} C] {J : Type w} {X : J → C}

/-- The edges of a diagram whose indices and objects are the family `X`. -/
structure Edges (X : J → C) where
  E : J → J → Type t
  arr : ∀ {i j : J}, E i j → (X i ⟶ X j)

/-- The indices of `D`, with the edges of `D`. -/
def Shape (_D : Edges.{v, u, w, t} X) : Type w := J

instance (D : Edges.{v, u, w, t} X) : Quiver.{t} (Shape D) := ⟨fun i j => D.E i j⟩

/-- The diagram with these objects and edges. -/
def Edges.diagram (D : Edges.{v, u, w, t} X) : Diagram (Shape D) C where
  obj := X
  map e := D.arr e

/-- The edges of a diagram. -/
def edgesOf [Quiver.{t} J] (D : Diagram J C) : Edges D.obj := ⟨fun i j => i ⟶ j, D.map⟩

/-- Every diagram is given by its objects and its edges, with the same cones and limits. -/
theorem everyDiagram [Quiver.{t} J] (D : Diagram J C) {L : C} (l : ∀ j, L ⟶ D.obj j) :
    (Cone D l ↔ Cone (edgesOf D).diagram l) ∧ (Limit D l ↔ Limit (edgesOf D).diagram l) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- cat.diagram-size.closure. A path follows finitely many edges. -/
inductive Path (D : Edges.{v, u, w, t} X) (i : J) : J → Type (max w t)
  | nil : Path D i i
  | snoc {k j : J} (q : Path D i k) (e : D.E k j) : Path D i j

/-- The composite of a path. -/
def Path.comp {D : Edges.{v, u, w, t} X} {i : J} : ∀ {j : J}, Path D i j → (X i ⟶ X j)
  | _, .nil => 𝟙 (X i)
  | _, .snoc q e => q.comp ≫ D.arr e

/-- Follow `p` and then `q`. -/
def Path.then {D : Edges.{v, u, w, t} X} {i j : J} (p : Path D i j) : ∀ {k : J}, Path D j k → Path D i k
  | _, .nil => p
  | _, .snoc q e => .snoc (p.then q) e

theorem Path.comp_then {D : Edges.{v, u, w, t} X} {i j : J} (p : Path D i j) :
    ∀ {k : J} (q : Path D j k), (p.then q).comp = p.comp ≫ q.comp
  | _, .nil => (Category.comp_id _).symm
  | _, .snoc q e => by
    change (p.then q).comp ≫ D.arr e = p.comp ≫ (q.comp ≫ D.arr e)
    rw [p.comp_then q, Category.assoc]

/-- The path with one edge. -/
def Path.one {D : Edges.{v, u, w, t} X} {i j : J} (e : D.E i j) : Path D i j := .snoc .nil e

theorem Path.comp_one {D : Edges.{v, u, w, t} X} {i j : J} (e : D.E i j) :
    (Path.one e).comp = D.arr e := Category.id_comp _

/-- cat.diagram-size.closure. One edge from `i` to `j` for each arrow that is the composite of a path
from `i` to `j`. -/
def closure (D : Edges.{v, u, w, t} X) : Edges.{v, u, w, v} X where
  E i j := {h : X i ⟶ X j // ∃ p : Path D i j, p.comp = h}
  arr h := h.1

/-- cat.diagram-size.closure. `D'` contains `D`. -/
def Contains (D' : Edges.{v, u, w, t'} X) (D : Edges.{v, u, w, t} X) : Prop :=
  ∀ {i j : J} (e : D.E i j), ∃ e' : D'.E i j, D'.arr e' = D.arr e

/-- cat.diagram-size.closure-laws. Identity arrows and composites occur on edges. -/
structure Closed (D : Edges.{v, u, w, t} X) : Prop where
  id : ∀ i, ∃ e : D.E i i, D.arr e = 𝟙 (X i)
  comp : ∀ {i j k : J} (e : D.E i j) (e' : D.E j k), ∃ e'' : D.E i k, D.arr e'' = D.arr e ≫ D.arr e'

/-! ### cat.diagram-size.closure-laws -/

/-- cat.diagram-size.closure-laws.proof step 1. -/
theorem closure_closed (D : Edges.{v, u, w, t} X) : Closed (closure D) ∧ Contains (closure D) D := by
  refine ⟨⟨fun i => ⟨⟨𝟙 (X i), .nil, rfl⟩, rfl⟩, ?_⟩, fun e => ⟨⟨D.arr e, .one e, Path.comp_one e⟩, rfl⟩⟩
  rintro i j k ⟨_, p, rfl⟩ ⟨_, q, rfl⟩
  exact ⟨⟨p.comp ≫ q.comp, p.then q, p.comp_then q⟩, rfl⟩

/-- cat.diagram-size.closure-laws.proof step 2. Induction on the number of edges. -/
theorem path_occurs {D : Edges.{v, u, w, t} X} {D' : Edges.{v, u, w, t'} X} (closed : Closed D')
    (h : Contains D' D) {i : J} : ∀ {j : J} (p : Path D i j), ∃ e : D'.E i j, D'.arr e = p.comp
  | _, .nil => closed.id i
  | _, .snoc q e => by
    obtain ⟨first, hfirst⟩ := path_occurs closed h q
    obtain ⟨last, hlast⟩ := h e
    obtain ⟨both, hboth⟩ := closed.comp first last
    refine ⟨both, ?_⟩
    rw [hboth, hfirst, hlast]
    rfl

/-- The indices of `D`, as the objects of a category. -/
def Indices (_D : Edges.{v, u, w, t} X) : Type w := J

/-- cat.diagram-size.closure-laws.proof step 3. The category of indices. -/
instance closureCategory (D : Edges.{v, u, w, t} X) : Category.{v} (Indices D) where
  Hom i j := (closure D).E i j
  id i := ⟨𝟙 (X i), .nil, rfl⟩
  comp x y := ⟨x.1 ≫ y.1, by
    obtain ⟨_, p, rfl⟩ := x
    obtain ⟨_, q, rfl⟩ := y
    exact ⟨p.then q, p.comp_then q⟩⟩
  id_comp x := Subtype.ext (Category.id_comp x.1)
  comp_id x := Subtype.ext (Category.comp_id x.1)
  assoc x y z := Subtype.ext (Category.assoc x.1 y.1 z.1)

/-- cat.diagram-size.closure-laws.proof step 3. Forget the two ends. -/
def forgetEnds (D : Edges.{v, u, w, t} X) : Indices D ⥤ C where
  obj i := X i
  map x := x.1

/-- The arrow `h` occurs on an edge of `D`, between any two indices. -/
def Occurs (D : Edges.{v, u, w, t} X) {A B : C} (h : A ⟶ B) : Prop :=
  ∃ (i j : J) (hA : X i = A) (hB : X j = B) (e : D.E i j), D.arr e = eqToHom hA ≫ h ≫ eqToHom hB.symm

theorem occurs_arr (D : Edges.{v, u, w, t} X) {i j : J} (e : D.E i j) : Occurs D (D.arr e) :=
  ⟨i, j, rfl, rfl, e, by simp⟩

/-- A subcategory contains the objects and arrows of `D`. -/
def Holds (S : Subcategory C) (D : Edges.{v, u, w, t} X) : Prop :=
  (∀ i, S.obj (X i)) ∧ ∀ {i j : J} (e : D.E i j), S.arr (D.arr e)

/-- `S` is the smallest subcategory that contains the objects and arrows of `D`. -/
def Smallest (S : Subcategory C) (D : Edges.{v, u, w, t} X) : Prop :=
  Holds S D ∧ ∀ T : Subcategory C, Holds T D →
    (∀ A, S.obj A → T.obj A) ∧ ∀ {A B : C} (f : A ⟶ B), S.arr f → T.arr f

/-- cat.diagram-size.closure-laws.proof step 4. The objects of `D` and the arrows of its closure, when
different indices carry different objects. -/
def closureSubcategory (D : Edges.{v, u, w, t} X) (inj : Function.Injective X) : Subcategory C where
  obj A := ∃ i, X i = A
  arr h := Occurs (closure D) h
  ends := by
    rintro A B h ⟨i, j, hA, hB, _⟩
    exact ⟨⟨i, hA⟩, j, hB⟩
  id := by
    rintro _ ⟨i, rfl⟩
    exact occurs_arr (closure D) ⟨𝟙 (X i), .nil, rfl⟩
  comp := by
    rintro _ _ _ h h' ⟨i, j, rfl, rfl, e, he⟩ ⟨k, m, hk, rfl, e', he'⟩
    -- The objects agree, so the indices agree.
    obtain rfl := inj hk
    obtain ⟨both, hboth⟩ := (closure_closed D).1.comp e e'
    refine ⟨i, m, rfl, rfl, both, ?_⟩
    rw [hboth, he, he']
    simp

/-- cat.diagram-size.closure-laws.proof step 4. A subcategory that contains `D` contains the composite
of every path. -/
theorem path_in_subcategory {D : Edges.{v, u, w, t} X} {T : Subcategory C} (h : Holds T D) {i : J} :
    ∀ {j : J} (p : Path D i j), T.arr p.comp
  | _, .nil => T.id _ (h.1 i)
  | _, .snoc q e => T.comp _ _ (path_in_subcategory h q) (h.2 e)

/-- cat.diagram-size.closure-laws.proof, clauses 1 to 4. -/
theorem closureLaws (D : Edges.{v, u, w, t} X) :
    (Closed (closure D) ∧ Contains (closure D) D) ∧
    (∀ D' : Edges.{v, u, w, t'} X, Closed D' → Contains D' D → Contains D' (closure D)) ∧
    ((∀ i : Indices D, (forgetEnds D).obj i = X i) ∧
      ∀ {i j : Indices D} (x y : i ⟶ j), (forgetEnds D).map x = (forgetEnds D).map y → x = y) ∧
    (∀ inj : Function.Injective X, Smallest (closureSubcategory D inj) D) := by
  refine ⟨closure_closed D, ?_, ⟨fun _ => rfl, fun _ _ => Subtype.ext⟩, fun inj => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rintro D' closed h i j ⟨_, p, rfl⟩
    exact path_occurs closed h p
  · exact fun i => ⟨i, rfl⟩
  · intro i j e
    obtain ⟨e', he'⟩ := (closure_closed D).2 e
    rw [← he']
    exact occurs_arr (closure D) e'
  · intro T holds
    refine ⟨?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact holds.1 i
    · rintro _ _ f ⟨i, j, rfl, rfl, ⟨_, p, rfl⟩, he⟩
      have same : p.comp = f := by simpa [closure] using he
      rw [← same]
      exact path_in_subcategory holds p

end

/-! ### The example after cat.diagram-size.closure-laws -/

section

variable {C : Type u} [Category.{v} C]

inductive Four
  | one
  | two
  | three
  | four

inductive SeparateEdge : Four → Four → Type
  | f : SeparateEdge .one .two
  | g : SeparateEdge .three .four

/-- The objects `X`, `Y`, `Y`, `Z`. -/
def fourObjects (X Y Z : C) : Four → C
  | .one => X
  | .two => Y
  | .three => Y
  | .four => Z

/-- The edges `f` from the first index to the second, and `g` from the third to the fourth. -/
def fourEdges {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) : Edges (fourObjects X Y Z) where
  E := SeparateEdge
  arr | .f => f | .g => g

/-- The loops with the identity arrows, the edge `f` and the edge `g`. -/
inductive Listed {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ i j : Four, (fourObjects X Y Z i ⟶ fourObjects X Y Z j) → Prop
  | id (i : Four) : Listed f g i i (𝟙 _)
  | f : Listed f g .one .two f
  | g : Listed f g .three .four g

theorem listed {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) {i : Four} :
    ∀ {j : Four} (p : Path (fourEdges f g) i j), Listed f g i j p.comp
  | _, .nil => .id i
  | _, .snoc (k := k) q e => by
    have before := listed f g q
    change Listed f g i _ (q.comp ≫ (fourEdges f g).arr e)
    generalize q.comp = h at before
    cases e with
    | f =>
      cases before with
      | id =>
        have same : 𝟙 X ≫ f = f := Category.id_comp f
        exact same.symm ▸ Listed.f
    | g =>
      cases before with
      | id =>
        have same : 𝟙 Y ≫ g = g := Category.id_comp g
        exact same.symm ▸ Listed.g

/-- cat.diagram-size.closure-laws, the paragraph on the condition. The closure has the listed arrows
only. The composite is not among them, so they are not the arrows of a subcategory. -/
theorem fourIndices {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (hXY : X ≠ Y) (hYZ : Y ≠ Z) (hXZ : X ≠ Z) :
    (∀ {i j : Four} (h : fourObjects X Y Z i ⟶ fourObjects X Y Z j),
      (∃ p : Path (fourEdges f g) i j, p.comp = h) ↔ Listed f g i j h) ∧
    (Occurs (closure (fourEdges f g)) f ∧ Occurs (closure (fourEdges f g)) g ∧
      ¬Occurs (closure (fourEdges f g)) (f ≫ g)) ∧
    ¬∃ S : Subcategory C, ∀ {A B : C} (h : A ⟶ B), S.arr h ↔ Occurs (closure (fourEdges f g)) h := by
  have hf : Occurs (closure (fourEdges f g)) f :=
    occurs_arr (closure (fourEdges f g)) (i := Four.one) (j := Four.two)
      ⟨f, .one .f, Path.comp_one (D := fourEdges f g) .f⟩
  have hg : Occurs (closure (fourEdges f g)) g :=
    occurs_arr (closure (fourEdges f g)) (i := Four.three) (j := Four.four)
      ⟨g, .one .g, Path.comp_one (D := fourEdges f g) .g⟩
  have missing : ¬Occurs (closure (fourEdges f g)) (f ≫ g) := by
    rintro ⟨i, j, hA, hB, ⟨h, p, rfl⟩, _⟩
    have one := listed f g p
    generalize p.comp = h at one
    cases one with
    | id => exact hXZ (hA.symm.trans hB)
    | f => exact hYZ hB
    | g => exact hXY hA.symm
  refine ⟨fun h => ⟨?_, ?_⟩, ⟨hf, hg, missing⟩, ?_⟩
  · rintro ⟨p, rfl⟩
    exact listed f g p
  · rintro (i | _ | _)
    · exact ⟨.nil, rfl⟩
    · exact ⟨.one .f, Path.comp_one (D := fourEdges f g) .f⟩
    · exact ⟨.one .g, Path.comp_one (D := fourEdges f g) .g⟩
  · rintro ⟨S, hS⟩
    exact missing ((hS _).mp (S.comp f g ((hS f).mpr hf) ((hS g).mpr hg)))

end

/-! ### cat.diagram-size.same-cones -/

section

variable {C : Type u} [Category.{v} C] {J : Type w} {X : J → C}

/-- cat.diagram-size.same-cones.proof step 1. The equation of a cone along a path. -/
theorem alongPath {D : Edges.{v, u, w, t} X} {V : C} {a : ∀ j, V ⟶ X j} (h : Cone D.diagram a)
    {i : J} : ∀ {j : J} (p : Path D i j), a i ≫ p.comp = a j
  | _, .nil => Category.comp_id _
  | _, .snoc (k := k) (j := j) q e => by
    have last : a k ≫ D.arr e = a j := h (i := k) (j := j) e
    calc
      a i ≫ (q.comp ≫ D.arr e) = (a i ≫ q.comp) ≫ D.arr e := (Category.assoc _ _ _).symm
      _ = a k ≫ D.arr e := by rw [alongPath h q]
      _ = a j := last

/-- cat.diagram-size.same-cones.proof step 2. -/
theorem cone_iff {D : Edges.{v, u, w, t} X} {D' : Edges.{v, u, w, t'} X} (big : Contains D' D)
    (small : Contains (closure D) D') {V : C} (a : ∀ j, V ⟶ X j) :
    Cone D.diagram a ↔ Cone D'.diagram a := by
  constructor
  · intro h i j e
    obtain ⟨⟨_, p, rfl⟩, hp⟩ := small (i := i) (j := j) e
    exact (congrArg (a i ≫ ·) hp.symm).trans (alongPath h p)
  · intro h i j e
    obtain ⟨e', he'⟩ := big (i := i) (j := j) e
    exact (congrArg (a i ≫ ·) he'.symm).trans (h (i := i) (j := j) e')

/-- cat.diagram-size.same-cones.proof step 3. The same condition on an arrow for both diagrams. -/
theorem limit_iff {D : Edges.{v, u, w, t} X} {D' : Edges.{v, u, w, t'} X}
    (same : ∀ {V : C} (a : ∀ j, V ⟶ X j), Cone D.diagram a ↔ Cone D'.diagram a) {L : C}
    (l : ∀ j, L ⟶ X j) : Limit D.diagram l ↔ Limit D'.diagram l :=
  ⟨fun h => ⟨(same l).mp h.cone, fun S a ha => h.mediate S a ((same a).mpr ha)⟩,
    fun h => ⟨(same l).mpr h.cone, fun S a ha => h.mediate S a ((same a).mp ha)⟩⟩

/-- cat.diagram-size.same-cones.proof step 3. The same vertex, legs and arrows. -/
def changeEdges {D : Edges.{v, u, w, t} X} {D' : Edges.{v, u, w, t'} X}
    (same : ∀ {V : C} (a : ∀ j, V ⟶ X j), Cone D.diagram a ↔ Cone D'.diagram a) :
    ConeOver D.diagram ⥤ ConeOver D'.diagram where
  obj c := ⟨c.vertex, c.leg, (same c.leg).mp c.comm⟩
  map x := ⟨x.1, x.2⟩

/-- cat.diagram-size.same-cones.proof step 4. The reversed diagram. -/
def rev (D : Edges.{v, u, w, t} X) : Edges.{v, u, w, t} (fun j => op (X j)) where
  E i j := D.E j i
  arr e := (D.arr e).op

/-- A path from `i` to `j` becomes a path from `j` to `i`. -/
theorem revPath {D : Edges.{v, u, w, t} X} {i : J} :
    ∀ {j : J} (p : Path D i j), ∃ q : Path (rev D) j i, q.comp = p.comp.op
  | _, .nil => ⟨.nil, rfl⟩
  | _, .snoc (k := k) (j := j) p e => by
    obtain ⟨q, hq⟩ := revPath p
    exact ⟨(Path.one (D := rev D) (i := j) (j := k) e).then q, (Path.comp_then _ _).trans
      (congrArg₂ (· ≫ ·) (Path.comp_one (D := rev D) (i := j) (j := k) e) hq)⟩

theorem pathBack {D : Edges.{v, u, w, t} X} {j : J} :
    ∀ {i : J} (q : Path (rev D) j i), ∃ p : Path D i j, p.comp = q.comp.unop
  | _, .nil => ⟨.nil, rfl⟩
  | _, .snoc (k := k) (j := i) q e => by
    obtain ⟨p, hp⟩ := pathBack q
    exact ⟨(Path.one (D := D) (i := i) (j := k) e).then p, (Path.comp_then _ _).trans
      (congrArg₂ (· ≫ ·) (Path.comp_one (D := D) (i := i) (j := k) e) hp)⟩

/-- cat.diagram-size.same-cones.proof step 4. The closure of the reversed diagram is the reversed
closure. -/
theorem closureRev (D : Edges.{v, u, w, t} X) :
    Contains (closure (rev D)) (rev (closure D)) ∧ Contains (rev (closure D)) (closure (rev D)) := by
  constructor
  · rintro i j ⟨_, p, rfl⟩
    obtain ⟨q, hq⟩ := revPath p
    exact ⟨⟨_, q, rfl⟩, hq⟩
  · rintro i j ⟨_, q, rfl⟩
    obtain ⟨p, hp⟩ := pathBack q
    exact ⟨⟨_, p, rfl⟩, congrArg Quiver.Hom.op hp⟩

/-- Cocones and colimits are cones and limits of the reversed diagram, as in `LimitCones.dual`. Here
the indices keep their names. -/
theorem cocone_rev {D : Edges.{v, u, w, t} X} {V : C} (a : ∀ j, X j ⟶ V) :
    Cocone D.diagram a ↔ Cone (rev D).diagram fun j => (a j).op :=
  ⟨fun h i j e => congrArg Quiver.Hom.op (h (i := j) (j := i) e),
    fun h i j e => congrArg Quiver.Hom.unop (h (i := j) (j := i) e)⟩

theorem colimit_rev {D : Edges.{v, u, w, t} X} {L : C} (l : ∀ j, X j ⟶ L) :
    Colimit D.diagram l ↔ Limit (rev D).diagram fun j => (l j).op := by
  constructor
  · intro h
    refine ⟨fun {i j} e => (cocone_rev l).mp h.cocone e, fun S a ha => ?_⟩
    obtain ⟨x, hx, only⟩ := h.mediate S.unop (fun j => (a j).unop)
      fun {i j} e => (cocone_rev (D := D) fun j => (a j).unop).mpr ha e
    exact ⟨x.op, fun j => congrArg Quiver.Hom.op (hx j), fun y hy =>
      congrArg Quiver.Hom.op (only y.unop fun j => congrArg Quiver.Hom.unop (hy j))⟩
  · intro h
    refine ⟨fun {i j} e => (cocone_rev l).mpr h.cone e, fun S a ha => ?_⟩
    obtain ⟨x, hx, only⟩ := h.mediate (op S) (fun j => (a j).op)
      fun {i j} e => (cocone_rev a).mp ha e
    exact ⟨x.unop, fun j => congrArg Quiver.Hom.unop (hx j), fun y hy =>
      congrArg Quiver.Hom.unop (only y.op fun j => congrArg Quiver.Hom.op (hy j))⟩

/-- cat.diagram-size.same-cones.proof step 4. The reversed diagrams are between the same bounds. -/
theorem revBetween {D : Edges.{v, u, w, t} X} {D' : Edges.{v, u, w, t'} X} (big : Contains D' D)
    (small : Contains (closure D) D') : Contains (rev D') (rev D) ∧
      Contains (closure (rev D)) (rev D') := by
  constructor
  · intro i j e
    obtain ⟨e', he'⟩ := big (i := j) (j := i) e
    exact ⟨e', congrArg Quiver.Hom.op he'⟩
  · intro i j e
    obtain ⟨e', he'⟩ := small (i := j) (j := i) e
    obtain ⟨e'', he''⟩ := (closureRev D).1 (i := i) (j := j) e'
    exact ⟨e'', he''.trans (congrArg Quiver.Hom.op he')⟩

/-- cat.diagram-size.same-cones.proof, clauses 1 to 4. -/
theorem sameCones {D : Edges.{v, u, w, t} X} {D' : Edges.{v, u, w, t'} X} (big : Contains D' D)
    (small : Contains (closure D) D') :
    (∀ {V : C} (a : ∀ j, V ⟶ X j), Cone D.diagram a →
      ∀ {i j : J} (p : Path D i j), a i ≫ p.comp = a j) ∧
    (∀ {V : C} (a : ∀ j, V ⟶ X j), Cone D.diagram a ↔ Cone D'.diagram a) ∧
    ((∃ (F : ConeOver D.diagram ⥤ ConeOver D'.diagram) (G : ConeOver D'.diagram ⥤ ConeOver D.diagram),
        F ⋙ G = 𝟭 _ ∧ G ⋙ F = 𝟭 _ ∧ (∀ c, (F.obj c).vertex = c.vertex ∧ HEq (F.obj c).leg c.leg) ∧
        ∀ {c d : ConeOver D.diagram} (x : c ⟶ d), HEq (F.map x).1 x.1) ∧
      ∀ {L : C} (l : ∀ j, L ⟶ X j), Limit D.diagram l ↔ Limit D'.diagram l) ∧
    (∀ {V : C} (a : ∀ j, X j ⟶ V), (Cocone D.diagram a ↔ Cocone D'.diagram a) ∧
      (Colimit D.diagram a ↔ Colimit D'.diagram a)) := by
  refine ⟨fun a h => alongPath h, cone_iff big small, ⟨?_, limit_iff (cone_iff big small)⟩,
    fun a => ?_⟩
  · exact ⟨changeEdges (cone_iff big small), changeEdges fun a => (cone_iff big small a).symm,
      rfl, rfl, fun _ => ⟨rfl, HEq.rfl⟩, fun _ => HEq.rfl⟩
  · obtain ⟨big', small'⟩ := revBetween big small
    rw [cocone_rev, cocone_rev, colimit_rev, colimit_rev]
    exact ⟨cone_iff big' small' _, limit_iff (cone_iff big' small') _⟩

/-- Some of the edges of `D`. -/
def keep (D : Edges.{v, u, w, t} X) (P : ∀ {i j : J}, D.E i j → Prop) : Edges.{v, u, w, t} X where
  E i j := {e : D.E i j // P e}
  arr e := D.arr e.1

/-- cat.diagram-size.same-cones, the remark on edges that are left out. Each of them is the composite
of a path of edges that stay, with the same ends. -/
theorem leaveOut (D : Edges.{v, u, w, t} X) (P : ∀ {i j : J}, D.E i j → Prop)
    (redundant : ∀ {i j : J} (e : D.E i j), ¬P e → ∃ p : Path (keep D P) i j, p.comp = D.arr e) :
    (∀ {V : C} (a : ∀ j, V ⟶ X j), Cone (keep D P).diagram a ↔ Cone D.diagram a) ∧
    (∀ {L : C} (l : ∀ j, L ⟶ X j), Limit (keep D P).diagram l ↔ Limit D.diagram l) := by
  have big : Contains D (keep D P) := fun e => ⟨e.1, rfl⟩
  have small : Contains (closure (keep D P)) D := fun e => by
    by_cases h : P e
    · exact ⟨⟨D.arr e, .one ⟨e, h⟩, Path.comp_one (D := keep D P) ⟨e, h⟩⟩, rfl⟩
    · exact ⟨⟨D.arr e, redundant e h⟩, rfl⟩
  exact ⟨cone_iff big small, limit_iff (cone_iff big small)⟩

/-! ### cat.diagram-size.first-index -/

/-- cat.diagram-size.first-index.proof steps 3 and 4, for one arrow. -/
theorem isoTest {L Y : C} (k : L ⟶ Y) :
    (∀ (V : C) (c : V ⟶ Y), ∃! x : V ⟶ L, x ≫ k = c) ↔ IsIso k := by
  rw [isIso_iff]
  constructor
  · intro h
    -- Step 4. The two arrows `1` and `k`.
    obtain ⟨x, hx, _⟩ := h Y (𝟙 Y)
    have back : (k ≫ x) ≫ k = k := by rw [Category.assoc, hx, Category.comp_id]
    exact ⟨x, (h L k).unique back (Category.id_comp k), hx⟩
  · -- Step 3. An isomorphism is enough.
    rintro ⟨k', inv⟩ V c
    refine ⟨c ≫ k', ?_, ?_⟩
    · change (c ≫ k') ≫ k = c
      rw [Category.assoc, inv.2, Category.comp_id]
    · rintro y rfl
      rw [Category.assoc, inv.1, Category.comp_id]

/-- cat.diagram-size.first-index. Exactly one edge from `r` to each other index, and no other edge. -/
structure Starts (J : Type w) [Quiver.{t} J] (r : J) where
  edge : ∀ j, j ≠ r → (r ⟶ j)
  only : ∀ {i j : J} (e : i ⟶ j), i = r ∧ ∃ h : j ≠ r, HEq e (edge j h)

section
variable [Quiver.{t} J] {r : J}

open Classical in
/-- The arrow of the edge from `r` to `j`, and the identity arrow for `j = r`. -/
noncomputable def first (D : Diagram J C) (st : Starts J r) (j : J) : D.obj r ⟶ D.obj j :=
  if h : j = r then eqToHom (congrArg D.obj h.symm) else D.map (st.edge j h)

theorem first_self (D : Diagram J C) (st : Starts J r) : first D st r = 𝟙 (D.obj r) := by
  simp [first]

theorem first_other (D : Diagram J C) (st : Starts J r) (j : J) (h : j ≠ r) :
    first D st j = D.map (st.edge j h) := dite_eq_right h

/-- cat.diagram-size.first-index.proof step 1. A cone is determined by its leg at `r`. -/
theorem firstCone (D : Diagram J C) (st : Starts J r) {V : C} (a : ∀ j, V ⟶ D.obj j) :
    Cone D a ↔ ∀ j, a j = a r ≫ first D st j := by
  constructor
  · intro h j
    by_cases hj : j = r
    · subst hj
      rw [first_self, Category.comp_id]
    · rw [first_other D st j hj]
      exact (h (st.edge j hj)).symm
  · intro h i j e
    obtain ⟨rfl, hj, he⟩ := st.only e
    obtain rfl := eq_of_heq he
    rw [← first_other D st j hj]
    exact (h j).symm

/-- cat.diagram-size.first-index.proof step 2. Only the leg at `r` has to be checked. -/
theorem firstTest (D : Diagram J C) (st : Starts J r) {L : C} {l : ∀ j, L ⟶ D.obj j}
    (h : Cone D l) : Limit D l ↔ ∀ (V : C) (c : V ⟶ D.obj r), ∃! x : V ⟶ L, x ≫ l r = c := by
  have legs := (firstCone D st l).mp h
  have all {V : C} (c : V ⟶ D.obj r) (x : V ⟶ L) (hx : x ≫ l r = c) (j : J) :
      x ≫ l j = c ≫ first D st j := by
    rw [legs j, ← Category.assoc, hx]
  constructor
  · intro lim V c
    have cone : Cone D fun j => c ≫ first D st j := by
      rw [firstCone D st]
      intro j
      rw [first_self, Category.comp_id]
    obtain ⟨x, hx, only⟩ := lim.mediate V _ cone
    refine ⟨x, (hx r).trans (by rw [first_self, Category.comp_id]), fun y hy => only y (all c y hy)⟩
  · intro test
    refine ⟨h, fun V a ha => ?_⟩
    obtain ⟨x, hx, only⟩ := test V (a r)
    exact ⟨x, fun j => (all (a r) x hx j).trans ((firstCone D st a).mp ha j).symm,
      fun y hy => only y (hy r)⟩

/-- cat.diagram-size.first-index, clauses 1 and 2. -/
theorem firstIndexGeneral (D : Diagram J C) (st : Starts J r) :
    Limit D (first D st) ∧
    (∀ {L : C} (l : ∀ j, L ⟶ D.obj j), Cone D l → (Limit D l ↔ IsIso (l r))) ∧
    ∀ {L : C} (l : ∀ j, L ⟶ D.obj j),
      Limit D l ↔ ∃ o : L ⟶ D.obj r, IsIso o ∧ ∀ j, l j = o ≫ first D st j := by
  have test {L : C} (l : ∀ j, L ⟶ D.obj j) (h : Cone D l) : Limit D l ↔ IsIso (l r) :=
    (firstTest D st h).trans (isoTest (l r))
  have all {L : C} (l : ∀ j, L ⟶ D.obj j) :
      Limit D l ↔ ∃ o : L ⟶ D.obj r, IsIso o ∧ ∀ j, l j = o ≫ first D st j := by
    constructor
    · intro h
      exact ⟨l r, (test l h.cone).mp h, (firstCone D st l).mp h.cone⟩
    · rintro ⟨o, iso, legs⟩
      have atStart : l r = o := (legs r).trans (by rw [first_self, Category.comp_id])
      have cone : Cone D l := by
        rw [firstCone D st, atStart]
        exact legs
      refine (test l cone).mpr ?_
      rw [atStart]
      exact iso
  exact ⟨(all _).mpr ⟨𝟙 _, inferInstance, fun j => (Category.id_comp _).symm⟩, test, all⟩

end

/-- One edge between two indices. -/
inductive Arr
  | source
  | target

inductive ArrEdge : Arr → Arr → Type
  | f : ArrEdge .source .target

instance : Quiver.{0} Arr := ⟨ArrEdge⟩

/-- The diagram with the single arrow `f`. -/
def single {A B : C} (f : A ⟶ B) : Diagram Arr C where
  obj | .source => A | .target => B
  map | .f => f

def singleLegs {A B V : C} (f : A ⟶ B) (a : V ⟶ A) (b : V ⟶ B) : ∀ j, V ⟶ (single f).obj j
  | .source => a
  | .target => b

/-- The three indices of a wedge. -/
inductive Wed
  | left
  | middle
  | right

inductive WedEdge : Wed → Wed → Type
  | f : WedEdge .middle .left
  | g : WedEdge .middle .right

instance : Quiver.{0} Wed := ⟨WedEdge⟩

/-- The wedge with the arrows `f` and `g` out of `B`. -/
def wedge {A B Z : C} (f : B ⟶ A) (g : B ⟶ Z) : Diagram Wed C where
  obj | .left => A | .middle => B | .right => Z
  map | .f => f | .g => g

def wedgeLegs {A B Z V : C} (f : B ⟶ A) (g : B ⟶ Z) (b : V ⟶ A) (a : V ⟶ B) (c : V ⟶ Z) :
    ∀ j, V ⟶ (wedge f g).obj j
  | .left => b
  | .middle => a
  | .right => c

def startsPoint : Starts (Points PUnit.{w+1}) PUnit.unit where
  edge _ h := (h rfl).elim
  only e := nomatch e

def startsArr : Starts Arr .source where
  edge | .source, h => (h rfl).elim | .target, _ => ArrEdge.f
  only | .f => ⟨rfl, nofun, HEq.rfl⟩

def startsWed : Starts Wed .middle where
  edge | .middle, h => (h rfl).elim | .left, _ => WedEdge.f | .right, _ => WedEdge.g
  only
    | .f => ⟨rfl, nofun, HEq.rfl⟩
    | .g => ⟨rfl, nofun, HEq.rfl⟩

/-- cat.diagram-size.first-index.proof step 5, one object. -/
theorem oneObject (A : C) {L : C} (o : L ⟶ A) :
    Limit (family fun _ : PUnit.{w+1} => A) (fun _ => o) ↔ IsIso o :=
  (firstIndexGeneral _ startsPoint).2.1 _ fun e => isEmptyElim e

/-- cat.diagram-size.first-index.proof step 5, one arrow. -/
theorem oneArrow {A B : C} (f : A ⟶ B) :
    Limit (single f) (singleLegs f (𝟙 A) f) ∧
    ∀ {L : C} (a : L ⟶ A) (b : L ⟶ B),
      Limit (single f) (singleLegs f a b) ↔ IsIso a ∧ b = a ≫ f := by
  have other : first (single f) startsArr .target = f :=
    first_other (single f) startsArr .target nofun
  have self : first (single f) startsArr .source = 𝟙 A := first_self (single f) startsArr
  have all {L : C} (a : L ⟶ A) (b : L ⟶ B) :
      Limit (single f) (singleLegs f a b) ↔ IsIso a ∧ b = a ≫ f := by
    refine ((firstIndexGeneral (single f) startsArr).2.2 _).trans ⟨?_, ?_⟩
    · rintro ⟨o, iso, legs⟩
      have ha : a = o := (legs .source).trans ((congrArg (o ≫ ·) self).trans (Category.comp_id o))
      have hb : b = o ≫ f := (legs .target).trans (congrArg (o ≫ ·) other)
      rw [ha]
      exact ⟨iso, hb⟩
    · rintro ⟨iso, hb⟩
      exact ⟨a, iso, fun
        | .source => ((congrArg (a ≫ ·) self).trans (Category.comp_id a)).symm
        | .target => hb.trans (congrArg (a ≫ ·) other).symm⟩
  exact ⟨(all _ _).mpr ⟨inferInstance, (Category.id_comp f).symm⟩, all⟩

/-- cat.diagram-size.first-index.proof step 5, a wedge. -/
theorem oneWedge {A B Z : C} (f : B ⟶ A) (g : B ⟶ Z) :
    Limit (wedge f g) (wedgeLegs f g f (𝟙 B) g) ∧
    ∀ {L : C} (b : L ⟶ A) (a : L ⟶ B) (c : L ⟶ Z),
      Limit (wedge f g) (wedgeLegs f g b a c) ↔ IsIso a ∧ b = a ≫ f ∧ c = a ≫ g := by
  have left : first (wedge f g) startsWed .left = f := first_other (wedge f g) startsWed .left nofun
  have right : first (wedge f g) startsWed .right = g :=
    first_other (wedge f g) startsWed .right nofun
  have self : first (wedge f g) startsWed .middle = 𝟙 B := first_self (wedge f g) startsWed
  have all {L : C} (b : L ⟶ A) (a : L ⟶ B) (c : L ⟶ Z) :
      Limit (wedge f g) (wedgeLegs f g b a c) ↔ IsIso a ∧ b = a ≫ f ∧ c = a ≫ g := by
    refine ((firstIndexGeneral (wedge f g) startsWed).2.2 _).trans ⟨?_, ?_⟩
    · rintro ⟨o, iso, legs⟩
      have ha : a = o := (legs .middle).trans ((congrArg (o ≫ ·) self).trans (Category.comp_id o))
      have hb : b = o ≫ f := (legs .left).trans (congrArg (o ≫ ·) left)
      have hc : c = o ≫ g := (legs .right).trans (congrArg (o ≫ ·) right)
      rw [ha]
      exact ⟨iso, hb, hc⟩
    · rintro ⟨iso, hb, hc⟩
      exact ⟨a, iso, fun
        | .middle => ((congrArg (a ≫ ·) self).trans (Category.comp_id a)).symm
        | .left => hb.trans (congrArg (a ≫ ·) left).symm
        | .right => hc.trans (congrArg (a ≫ ·) right).symm⟩
  exact ⟨(all _ _ _).mpr ⟨inferInstance, (Category.id_comp f).symm, (Category.id_comp g).symm⟩, all⟩

/-- cat.diagram-size.first-index.proof, clauses 1 to 5. -/
theorem firstIndex :
    (∀ {J : Type w} [Quiver.{t} J] {r : J} (D : Diagram J C) (st : Starts J r),
      (first D st r = 𝟙 (D.obj r) ∧ ∀ j h, first D st j = D.map (st.edge j h)) ∧
      Limit D (first D st) ∧
      (∀ {L : C} (l : ∀ j, L ⟶ D.obj j), Cone D l → (Limit D l ↔ IsIso (l r))) ∧
      ∀ {L : C} (l : ∀ j, L ⟶ D.obj j),
        Limit D l ↔ ∃ o : L ⟶ D.obj r, IsIso o ∧ ∀ j, l j = o ≫ first D st j) ∧
    (∀ {A L : C} (o : L ⟶ A), Limit (family fun _ : PUnit.{w+1} => A) (fun _ => o) ↔ IsIso o) ∧
    (∀ {A B : C} (f : A ⟶ B), Limit (single f) (singleLegs f (𝟙 A) f) ∧
      ∀ {L : C} (a : L ⟶ A) (b : L ⟶ B),
        Limit (single f) (singleLegs f a b) ↔ IsIso a ∧ b = a ≫ f) ∧
    (∀ {A B Z : C} (f : B ⟶ A) (g : B ⟶ Z), Limit (wedge f g) (wedgeLegs f g f (𝟙 B) g) ∧
      ∀ {L : C} (b : L ⟶ A) (a : L ⟶ B) (c : L ⟶ Z),
        Limit (wedge f g) (wedgeLegs f g b a c) ↔ IsIso a ∧ b = a ≫ f ∧ c = a ≫ g) :=
  ⟨fun D st => ⟨⟨first_self D st, first_other D st⟩, firstIndexGeneral D st⟩,
    fun o => oneObject _ o, oneArrow, oneWedge⟩

/-! ### The examples of cat.diagram-size.same-cones -/

/-- A loop at each of the two indices. -/
inductive Loop : Two → Two → Type
  | at (j : Two) : Loop j j

/-- The objects `A` and `B`, each with its identity arrow as a loop. -/
def loops (A B : C) : Edges (two A B).obj where
  E := Loop
  arr := fun {i j} e => match i, j, e with
    | _, _, .at j => 𝟙 ((two A B).obj j)

/-- x.cat.diagram-size.five-queries.solution (a). The loops ask for nothing. -/
theorem loopLimits {A B P : C} (p : P ⟶ A) (q : P ⟶ B) :
    Limit (loops A B).diagram (twoLegs p q) ↔ Product p q := by
  have cone {V : C} (a : ∀ j, V ⟶ (two A B).obj j) : Cone (loops A B).diagram a := by
    rintro i _ ⟨_⟩
    exact Category.comp_id (Y := (two A B).obj i) (a i)
  refine Iff.trans ⟨fun h S a => h.mediate S a (cone a), fun h => ⟨cone _, fun S a _ => h S a⟩⟩
    (twoProduct p q)

/-- cat.diagram-size.same-cones, the example and the last paragraph. -/
theorem sameConesExamples {A B : C} :
    (∀ {P : C} (p : P ⟶ A) (q : P ⟶ B), Limit (loops A B).diagram (twoLegs p q) ↔ Product p q) ∧
    ∀ f g : A ⟶ B, g ≠ f → Limit (single f) (singleLegs f (𝟙 A) f) ∧
      ¬Cone (par f g) (parLegs f g (𝟙 A) f) ∧
      ∀ {E : C} (e : E ⟶ A), Limit (par f g) (parLegs f g e (e ≫ f)) ↔ Equaliser e f g := by
  refine ⟨loopLimits, fun f g different => ⟨(oneArrow f).1, fun h => ?_,
    fun e => (parallelPair f g e).1.trans (parallelPair f g e).2⟩⟩
  exact different ((Category.id_comp g).symm.trans ((parCone f g _).mp h).2)

/-! ### cat.diagram-size.subcategory -/

/-- A subcategory as a diagram: an index for each object and an edge for each arrow. -/
def asDiagram (S : Subcategory C) : Edges (fun A : {A : C // S.obj A} => A.1) where
  E A B := {f : A.1 ⟶ B.1 // S.arr f}
  arr f := f.1

/-- The intersection of all subcategories that contain `D` is the smallest one. -/
theorem smallestExists (D : Edges.{v, u, w, t} X) : ∃ S : Subcategory C, Smallest S D :=
  ⟨{  obj := fun A => ∀ T : Subcategory C, Holds T D → T.obj A
      arr := fun f => ∀ T : Subcategory C, Holds T D → T.arr f
      ends := fun f h => ⟨fun T hT => (T.ends f (h T hT)).1, fun T hT => (T.ends f (h T hT)).2⟩
      id := fun A h T hT => T.id A (h T hT)
      comp := fun f g hf hg T hT => T.comp f g (hf T hT) (hg T hT) },
    ⟨fun i _ hT => hT.1 i, fun e _ hT => hT.2 e⟩, fun T hT => ⟨fun _ h => h T hT, fun _ h => h T hT⟩⟩

/-- cat.diagram-size.subcategory, the last paragraph. If different indices carry different objects,
the smallest subcategory has the objects of `D` and the arrows of its closure, and every limit cone of
`D` is a limit cone of it, with the same legs. -/
theorem subcategoryWhenInjective (D : Edges.{v, u, w, t} X) (inj : Function.Injective X)
    (S : Subcategory C) (hS : Smallest S D) :
    (∀ A, S.obj A ↔ ∃ i, X i = A) ∧
    (∀ {A B : C} (f : A ⟶ B), S.arr f ↔ Occurs (closure D) f) ∧
    ∀ {L : C} (l : ∀ j, L ⟶ X j), Limit D.diagram l →
      ∃ m : ∀ A : {A : C // S.obj A}, L ⟶ A.1, Limit (asDiagram S).diagram m ∧
        ∀ i, m ⟨X i, hS.1.1 i⟩ = l i := by
  have small := (closureLaws.{v, u, w, t, 0} D).2.2.2 inj
  have objects (A : C) : S.obj A ↔ ∃ i, X i = A :=
    ⟨(hS.2 _ small.1).1 A, (small.2 S hS.1).1 A⟩
  have arrows {A B : C} (f : A ⟶ B) : S.arr f ↔ Occurs (closure D) f :=
    ⟨(hS.2 _ small.1).2 f, (small.2 S hS.1).2 f⟩
  refine ⟨objects, arrows, fun {L} l h => ?_⟩
  choose index same using fun A : {A : C // S.obj A} => (objects A.1).mp A.2
  have legs {i j : J} (e : i = j) : l i ≫ eqToHom (congrArg X e) = l j := by
    subst e
    exact Category.comp_id _
  let m : ∀ A : {A : C // S.obj A}, L ⟶ A.1 := fun A => l (index A) ≫ eqToHom (same A)
  have atIndex (i : J) : m ⟨X i, hS.1.1 i⟩ = l i := legs (inj (same ⟨X i, hS.1.1 i⟩))
  refine ⟨m, ⟨?_, fun V a ha => ?_⟩, atIndex⟩
  · -- The edges of `S` are edges of the closure.
    intro A B f
    obtain ⟨i, j, hA, hB, e, he⟩ := (arrows f.1).mp f.2
    obtain rfl : i = index A := inj (hA.trans (same A).symm)
    obtain rfl : j = index B := inj (hB.trans (same B).symm)
    have closureCone : Cone (closure D).diagram l :=
      (cone_iff (closure_closed D).2 (fun e => ⟨e, rfl⟩) l).mp h.cone
    have edge : l (index A) ≫ (closure D).arr e = l (index B) :=
      closureCone (i := index A) (j := index B) e
    change (l (index A) ≫ eqToHom (same A)) ≫ f.1 = l (index B) ≫ eqToHom (same B)
    rw [← edge, he]
    simp
  · -- A cone over `S` is a cone over `D`.
    have cone : Cone D.diagram fun i => a ⟨X i, hS.1.1 i⟩ := fun {i j} e =>
      ha (i := ⟨X i, hS.1.1 i⟩) (j := ⟨X j, hS.1.1 j⟩) ⟨D.arr e, hS.1.2 e⟩
    obtain ⟨x, hx, only⟩ := h.mediate V _ cone
    have move {A B : {A : C // S.obj A}} (e : A = B) :
        a A ≫ eqToHom (congrArg Subtype.val e) = a B := by
      subst e
      exact Category.comp_id _
    refine ⟨x, fun A => ?_, fun y hy => only y fun i => ?_⟩
    · have one : x ≫ (l (index A) ≫ eqToHom (same A)) = (x ≫ l (index A)) ≫ eqToHom (same A) :=
        (Category.assoc _ _ _).symm
      have two : (x ≫ l (index A)) ≫ eqToHom (same A) =
          a ⟨X (index A), hS.1.1 (index A)⟩ ≫ eqToHom (same A) :=
        congrArg (· ≫ eqToHom (same A)) (hx (index A))
      exact (one.trans two).trans
        (move (A := ⟨X (index A), hS.1.1 (index A)⟩) (B := A) (Subtype.ext (same A)))
    · rw [← atIndex i]
      exact hy ⟨X i, hS.1.1 i⟩

end

/-! ### The witness in sets -/

/-- cat.diagram-size.subcategory.witness. Two indices with the same object, and no edges. -/
def twice (A : Type) : Edges (C := Type) (fun _ : Two => A) where
  E _ _ := Empty
  arr e := nomatch e

/-- cat.diagram-size.subcategory.witness, the limits of `D`. They are the products. -/
theorem twiceLimits {A P : Type} (p q : P ⟶ A) :
    Limit (twice A).diagram (fun | .fst => p | .snd => q : ∀ _ : Two, P ⟶ A) ↔
      Product (C := Type) p q := by
  constructor
  · intro h S a b
    obtain ⟨x, hx, only⟩ := h.mediate S (fun | .fst => a | .snd => b) fun e => nomatch e
    exact ⟨x, ⟨hx .fst, hx .snd⟩, fun y hy => only y fun | .fst => hy.1 | .snd => hy.2⟩
  · intro h
    refine ⟨fun e => (nomatch e), fun S a _ => ?_⟩
    obtain ⟨x, hx, only⟩ := h S (a .fst) (a .snd)
    exact ⟨x, fun | .fst => hx.1 | .snd => hx.2, fun y hy => only y ⟨hy .fst, hy .snd⟩⟩

theorem twiceLimit (A : Type) : Limit (twice A).diagram
    (fun | .fst => ↾Prod.fst | .snd => ↾Prod.snd : ∀ _ : Two, (A × A : Type) ⟶ A) :=
  (twiceLimits _ _).mpr (pairs A A)

/-- The object `A` and its identity arrow. -/
def onlyIdentity (A : Type) : Subcategory Type where
  obj B := B = A
  arr {B B'} f := ∃ (h : B = A) (h' : B' = A), f = eqToHom (h.trans h'.symm)
  ends _ h := ⟨h.1, h.2.1⟩
  id _ h := ⟨h, h, rfl⟩
  comp := by
    rintro _ _ _ _ _ ⟨rfl, rfl, rfl⟩ ⟨_, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl⟩

/-- cat.diagram-size.subcategory.witness. The product with its four elements is a limit of the diagram,
and every limit of the smallest subcategory has two elements. -/
theorem witness (S : Subcategory Type) (hS : Smallest S (twice Bool)) :
    ((∀ {P : Type} (p q : P ⟶ Bool), Limit (twice Bool).diagram
        (fun | .fst => p | .snd => q : ∀ _ : Two, P ⟶ Bool) ↔ Product (C := Type) p q) ∧
      Limit (twice Bool).diagram
        (fun | .fst => ↾Prod.fst | .snd => ↾Prod.snd : ∀ _ : Two, (Bool × Bool : Type) ⟶ Bool)) ∧
    Nat.card (Bool × Bool) = 4 ∧
    ((∀ A, S.obj A ↔ A = Bool) ∧ ∀ f : Bool ⟶ Bool, S.arr f ↔ f = 𝟙 Bool) ∧
    (∀ {L : Type} (m : ∀ A : {A : Type // S.obj A}, L ⟶ A.1), Limit (asDiagram S).diagram m →
      Nat.card L = 2) ∧
    ¬∃ m : ∀ A : {A : Type // S.obj A}, (Bool × Bool : Type) ⟶ A.1, Limit (asDiagram S).diagram m := by
  have four : Nat.card (Bool × Bool) = 4 := by simp
  -- The smallest subcategory.
  have small := hS.2 (onlyIdentity Bool) ⟨fun _ => rfl, fun e => nomatch e⟩
  have objects (A : Type) : S.obj A ↔ A = Bool :=
    ⟨small.1 A, by rintro rfl; exact hS.1.1 .fst⟩
  have arrows (f : Bool ⟶ Bool) : S.arr f ↔ f = 𝟙 Bool := by
    constructor
    · intro h
      obtain ⟨_, _, same⟩ := small.2 f h
      exact same
    · rintro rfl
      exact S.id Bool (hS.1.1 .fst)
  -- Its limits. The loop can be left out, and one index without edges remains.
  let b : {A : Type // S.obj A} := ⟨Bool, hS.1.1 .fst⟩
  have one (A : {A : Type // S.obj A}) : A = b := Subtype.ext ((objects A.1).mp A.2)
  have limits {L : Type} (m : ∀ A : {A : Type // S.obj A}, L ⟶ A.1)
      (h : Limit (asDiagram S).diagram m) : Nat.card L = 2 := by
    let none := keep (asDiagram S) fun _ => False
    have rest : Limit none.diagram m := by
      refine ((leaveOut (asDiagram S) (fun _ => False) ?_).2 m).mpr h
      intro A B e _
      obtain rfl := one A
      obtain rfl := one B
      exact ⟨.nil, ((arrows e.1).mp e.2).symm⟩
    have starts : Starts (Shape none) b := ⟨fun _ hj => (hj (one _)).elim, fun e => e.2.elim⟩
    have iso : IsIso (m b) := ((firstIndexGeneral none.diagram starts).2.1 m rest.cone).mp rest
    have bijective := (isoSets (m b)).mp iso
    rw [Nat.card_congr (Equiv.ofBijective _ bijective)]
    exact Nat.card_eq_two_iff.mpr ⟨false, true, Bool.false_ne_true, by ext x; cases x <;> simp⟩
  refine ⟨⟨twiceLimits, twiceLimit Bool⟩, four, ⟨objects, arrows⟩, limits, ?_⟩
  · rintro ⟨m, h⟩
    have two := limits m h
    omega

/-- cat.diagram-size.subcategory. The claim is false. -/
theorem refuted : ¬∀ (J : Type) (X : J → Type) (D : Edges.{0, 1, 0, 0} X) (S : Subcategory Type),
    Smallest S D → ∀ (L : Type) (l : ∀ j, L ⟶ X j), Limit D.diagram l →
      ∃ m : ∀ A : {A : Type // S.obj A}, L ⟶ A.1, Limit (asDiagram S).diagram m := by
  intro claim
  obtain ⟨S, hS⟩ := smallestExists (twice Bool)
  exact (witness S hS).2.2.2.2 (claim Two _ (twice Bool) S hS _ _ (twiceLimit Bool))

/-! ### x.cat.diagram-size.closure and x.cat.diagram-size.five-queries -/

/-- x.cat.diagram-size.closure.solution (a), two edges. -/
theorem twoEdges {C : Type u} [Category.{v} C] {J : Type w} {X : J → C} {D : Edges.{v, u, w, t} X}
    {V : C} {a : ∀ j, V ⟶ X j} (h : Cone D.diagram a) {i j k : J} (e : D.E i k) (e' : D.E k j) :
    a i ≫ (D.arr e ≫ D.arr e') = a j := by
  have one : a i ≫ D.arr e = a k := h (i := i) (j := k) e
  have two : a k ≫ D.arr e' = a j := h (i := k) (j := j) e'
  calc
    a i ≫ (D.arr e ≫ D.arr e') = (a i ≫ D.arr e) ≫ D.arr e' := (Category.assoc _ _ _).symm
    _ = a k ≫ D.arr e' := by rw [one]
    _ = a j := two

/-- x.cat.diagram-size.closure.solution, parts (a) and (b). Part (c) is `witness`. -/
theorem closureSolution {C : Type u} [Category.{v} C] {J : Type w} {X : J → C}
    (D : Edges.{v, u, w, t} X) :
    (∀ {V : C} (a : ∀ j, V ⟶ X j), Cone D.diagram a → Cone (closure D).diagram a) ∧
    (∀ {V : C} (a : ∀ j, V ⟶ X j), Cone (closure D).diagram a → Cone D.diagram a) ∧
    ∀ {L : C} (l : ∀ j, L ⟶ X j), Limit D.diagram l ↔ Limit (closure D).diagram l := by
  have same {V : C} (a : ∀ j, V ⟶ X j) : Cone D.diagram a ↔ Cone (closure D).diagram a :=
    cone_iff (closure_closed D).2 (fun e => ⟨e, rfl⟩) a
  exact ⟨fun a => (same a).mp, fun a => (same a).mpr, limit_iff same⟩

/-- In sets, a product of a finite family of sets with two elements has two to the power of the number
of indices as its number of elements. -/
theorem productSize {J : Type} [Fintype J] {P : Type} (p : ∀ _ : J, P ⟶ Bool)
    (h : FamilyProduct (C := Type) p) : Nat.card P = 2 ^ Fintype.card J := by
  classical
  obtain ⟨i, _, _⟩ := FamilyProducts.comparison h (FamilyProducts.setProduct fun _ : J => Bool)
  have bijective := (isoSets i.hom).mp inferInstance
  rw [Nat.card_congr (Equiv.ofBijective _ bijective)]
  simp

/-- x.cat.diagram-size.five-queries.solution, the answers (a) to (e). -/
theorem fiveQueries {C : Type u} [Category.{v} C] :
    (∀ {A B P : C} (p : P ⟶ A) (q : P ⟶ B),
      Limit (loops A B).diagram (twoLegs p q) ↔ Product p q) ∧
    (∀ {A L : C} (o : L ⟶ A), Limit (family fun _ : PUnit.{w+1} => A) (fun _ => o) ↔ IsIso o) ∧
    (∀ {X₁ X₂ X₃ P : C} (p₁ : P ⟶ X₁) (p₂ : P ⟶ X₂) (p₃ : P ⟶ X₃),
      Limit (family ![X₁, X₂, X₃]) (fun i : Fin 3 => match i with | 0 => p₁ | 1 => p₂ | 2 => p₃) ↔
        FiniteProducts.Triple p₁ p₂ p₃) ∧
    (∀ {A B : C} (f : A ⟶ B), Limit (single f) (singleLegs f (𝟙 A) f) ∧
      ∀ {L : C} (a : L ⟶ A) (b : L ⟶ B),
        Limit (single f) (singleLegs f a b) ↔ IsIso a ∧ b = a ≫ f) ∧
    (∀ {A B Z : C} (f : B ⟶ A) (g : B ⟶ Z), Limit (wedge f g) (wedgeLegs f g f (𝟙 B) g) ∧
      ∀ {L : C} (b : L ⟶ A) (a : L ⟶ B) (c : L ⟶ Z),
        Limit (wedge f g) (wedgeLegs f g b a c) ↔ IsIso a ∧ b = a ≫ f ∧ c = a ≫ g) :=
  ⟨loopLimits, oneObject _, fun _ _ _ => (noEdge (family ![_, _, _])).2 _, oneArrow, oneWedge⟩

/-- x.cat.diagram-size.five-queries.solution, the last questions. The category with two objects and
only identity arrows is `Discrete Bool`. -/
theorem lastQuestions :
    (¬∃ (P : Discrete Bool) (p : P ⟶ ⟨true⟩) (q : P ⟶ ⟨false⟩), Product p q) ∧
    (¬∃ (P : Discrete Bool) (p₁ : P ⟶ ⟨true⟩) (p₂ p₃ : P ⟶ ⟨false⟩),
      FiniteProducts.Triple p₁ p₂ p₃) ∧
    (∀ {P : Type} (p q : P ⟶ Bool), Product (C := Type) p q → Nat.card P = 4) ∧
    (∀ {P : Type} (p₁ p₂ p₃ : P ⟶ Bool), (∀ (S : Type) (a₁ a₂ a₃ : S ⟶ Bool),
      ∃! x : S ⟶ P, x ≫ p₁ = a₁ ∧ x ≫ p₂ = a₂ ∧ x ≫ p₃ = a₃) → Nat.card P = 8) ∧
    Nat.card Bool = 2 := by
  have apart (P : Discrete Bool) (p : P ⟶ ⟨true⟩) (q : P ⟶ ⟨false⟩) : False :=
    Bool.false_ne_true ((Discrete.eq_of_hom q).symm.trans (Discrete.eq_of_hom p))
  refine ⟨fun ⟨P, p, q, _⟩ => apart P p q, fun ⟨P, p, q, _, _⟩ => apart P p q, ?_, ?_, by simp⟩
  · intro P p q h
    have size := productSize (J := Bool) (fun | true => p | false => q) fun S a => by
      obtain ⟨x, hx, only⟩ := h S (a true) (a false)
      exact ⟨x, fun | true => hx.1 | false => hx.2, fun y hy => only y ⟨hy true, hy false⟩⟩
    simpa using size
  · intro P p₁ p₂ p₃ h
    have size := productSize (J := Fin 3)
      (fun i => match i with | 0 => p₁ | 1 => p₂ | 2 => p₃) fun S a => by
      obtain ⟨x, hx, only⟩ := h S (a 0) (a 1) (a 2)
      exact ⟨x, fun i => match i with | 0 => hx.1 | 1 => hx.2.1 | 2 => hx.2.2,
        fun y hy => only y ⟨hy 0, hy 1, hy 2⟩⟩
    simpa using size

end Arche.Lessons.Category.DiagramClosure

import Arche.Lessons.Category.Coequalisers
import Arche.Lessons.Category.Equalisers
import Arche.Lessons.Category.FiniteProducts
import Arche.Lessons.Category.LimitCones

/-!
Terminal objects, products and equalisers as limits, the dual statements, and the categories of wedges,
corners and forks (issue 500). In Lean, `f ≫ g` is the prose `g ∘ f`. The categories are built here and
compared with the category of cones by functors that undo each other. Mathlib's limits, forks, binary
fans and walking shapes are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.FamiliarLimits

open CategoryTheory Opposite Arche.Lessons.Category.Universal IsomorphismRules LimitCones

universe v u w t

section

variable {C : Type u} [Category.{v} C]

/-! ### Equal cones and equal maps of cones -/

section
variable {J : Type w} [Quiver.{t} J] {D : Diagram J C}

/-- Two cones with the same vertex and the same legs are equal. -/
theorem sameCone {c d : ConeOver D} (vertex : c.vertex = d.vertex)
    (legs : ∀ j, HEq (c.leg j) (d.leg j)) : c = d := by
  obtain ⟨V, a, ha⟩ := c
  obtain ⟨W, b, hb⟩ := d
  obtain rfl : V = W := vertex
  obtain rfl : a = b := funext fun j => eq_of_heq (legs j)
  rfl

/-- Maps between equal cones are equal when their arrows are. -/
theorem sameMap {c c' d d' : ConeOver D} (hc : c = c') (hd : d = d') (x : c ⟶ d) (y : c' ⟶ d')
    (h : HEq x.1 y.1) : HEq x y := by
  subst hc hd
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

end

/-! ### The shapes -/

/-- Two indices. -/
inductive Two
  | fst
  | snd

/-- There are no edges. -/
instance : Quiver.{0} Two := ⟨fun _ _ => Empty⟩

/-- The diagram with the objects `X` and `Y` and no edges. -/
def two (X Y : C) : Diagram Two C where
  obj | .fst => X | .snd => Y
  map e := nomatch e

/-- Two arrows, as the legs of a cone. -/
def twoLegs {X Y S : C} (a : S ⟶ X) (b : S ⟶ Y) : ∀ j, S ⟶ (two X Y).obj j
  | .fst => a
  | .snd => b

/-- Two arrows, as the legs of a cocone. -/
def twoColegs {X Y S : C} (a : X ⟶ S) (b : Y ⟶ S) : ∀ j, (two X Y).obj j ⟶ S
  | .fst => a
  | .snd => b

/-- The two indices of a parallel pair. -/
inductive Par
  | source
  | target

/-- Its two edges. -/
inductive ParEdge : Par → Par → Type
  | f : ParEdge .source .target
  | g : ParEdge .source .target

instance : Quiver.{0} Par := ⟨ParEdge⟩

/-- A parallel pair as a diagram. -/
def par {X Y : C} (f g : X ⟶ Y) : Diagram Par C where
  obj | .source => X | .target => Y
  map | .f => f | .g => g

/-- The legs of a cone over a parallel pair. -/
def parLegs {X Y W : C} (f g : X ⟶ Y) (k : W ⟶ X) (l : W ⟶ Y) : ∀ j, W ⟶ (par f g).obj j
  | .source => k
  | .target => l

/-- The legs of a cocone under a parallel pair. -/
def parColegs {X Y Z : C} (f g : X ⟶ Y) (l : X ⟶ Z) (k : Y ⟶ Z) : ∀ j, (par f g).obj j ⟶ Z
  | .source => l
  | .target => k

/-! ### cat.square.slice, cat.limits.wedge-category and cat.limits.fork-category -/

/-- cat.square.slice. An arrow into `X`. -/
structure Slice (X : C) where
  obj : C
  arrow : obj ⟶ X

instance sliceCategory (X : C) : Category (Slice X) where
  Hom s t := {x : s.obj ⟶ t.obj // x ≫ t.arrow = s.arrow}
  id s := ⟨𝟙 s.obj, Category.id_comp _⟩
  comp x y := ⟨x.1 ≫ y.1, by rw [Category.assoc, y.2, x.2]⟩
  id_comp x := Subtype.ext (Category.id_comp x.1)
  comp_id x := Subtype.ext (Category.comp_id x.1)
  assoc x y z := Subtype.ext (Category.assoc x.1 y.1 z.1)

/-- cat.limits.wedge-category. A wedge to `X` and `Y`. -/
structure Wedge (X Y : C) where
  vertex : C
  left : vertex ⟶ X
  right : vertex ⟶ Y

/-- cat.limits.wedge-category. The first wedge factors through the second by `x`. -/
def Wedge.Through {X Y : C} (s s' : Wedge X Y) (x : s.vertex ⟶ s'.vertex) : Prop :=
  x ≫ s'.left = s.left ∧ x ≫ s'.right = s.right

/-- x.cat.limits.recorded-ends.solution (b), composites. -/
theorem Wedge.Through.comp {X Y : C} {s s' s'' : Wedge X Y} {x : s.vertex ⟶ s'.vertex}
    {y : s'.vertex ⟶ s''.vertex} (hx : s.Through s' x) (hy : s'.Through s'' y) :
    s.Through s'' (x ≫ y) :=
  ⟨by rw [Category.assoc, hy.1, hx.1], by rw [Category.assoc, hy.2, hx.2]⟩

/-- x.cat.limits.recorded-ends.solution (b), identities. -/
theorem Wedge.through_id {X Y : C} (s : Wedge X Y) : s.Through s (𝟙 s.vertex) :=
  ⟨Category.id_comp _, Category.id_comp _⟩

/-- cat.limits.wedge-category. The category `C/XY`. -/
instance wedgeCategory (X Y : C) : Category (Wedge X Y) where
  Hom s s' := {x : s.vertex ⟶ s'.vertex // s.Through s' x}
  id s := ⟨𝟙 s.vertex, s.through_id⟩
  comp x y := ⟨x.1 ≫ y.1, x.2.comp y.2⟩
  id_comp x := Subtype.ext (Category.id_comp x.1)
  comp_id x := Subtype.ext (Category.comp_id x.1)
  assoc x y z := Subtype.ext (Category.assoc x.1 y.1 z.1)

/-- cat.limits.fork-category. A fork on `f` and `g`. -/
structure Fork {X Y : C} (f g : X ⟶ Y) where
  vertex : C
  arrow : vertex ⟶ X
  fork : arrow ≫ f = arrow ≫ g

/-- cat.limits.fork-category. The category of forks. -/
instance forkCategory {X Y : C} (f g : X ⟶ Y) : Category (Fork f g) where
  Hom s t := {x : s.vertex ⟶ t.vertex // x ≫ t.arrow = s.arrow}
  id s := ⟨𝟙 s.vertex, Category.id_comp _⟩
  comp x y := ⟨x.1 ≫ y.1, by rw [Category.assoc, y.2, x.2]⟩
  id_comp x := Subtype.ext (Category.id_comp x.1)
  comp_id x := Subtype.ext (Category.comp_id x.1)
  assoc x y z := Subtype.ext (Category.assoc x.1 y.1 z.1)

/-- A fork is an arrow into the common source. -/
def forkToSlice {X Y : C} (f g : X ⟶ Y) : Fork f g ⥤ Slice X where
  obj s := ⟨s.vertex, s.arrow⟩
  map x := ⟨x.1, x.2⟩

/-- For equal arrows every arrow into the source is a fork. -/
def sliceToFork {X Y : C} (f : X ⟶ Y) : Slice X ⥤ Fork f f where
  obj s := ⟨s.obj, s.arrow, rfl⟩
  map x := ⟨x.1, x.2⟩

/-- cat.limits.fork-category. The category of forks is the full subcategory of the slice category on
the forks. It is the whole slice category if `f = g`, and empty for two different elements of a
group. -/
theorem forksInSlice :
    (∀ {X Y : C} (f g : X ⟶ Y),
      (∀ s t : Fork f g, (forkToSlice f g).obj s = (forkToSlice f g).obj t → s = t) ∧
      (∀ a : Slice X, (∃ s, (forkToSlice f g).obj s = a) ↔ a.arrow ≫ f = a.arrow ≫ g) ∧
      ∀ s t : Fork f g, Function.Bijective fun x : s ⟶ t => (forkToSlice f g).map x) ∧
    (∀ {X Y : C} (f : X ⟶ Y), forkToSlice f f ⋙ sliceToFork f = 𝟭 _ ∧
      sliceToFork f ⋙ forkToSlice f f = 𝟭 _) ∧
    (∀ {G : Type w} [Group G] (g h x : G), g * x = h * x → g = h) := by
  refine ⟨fun f g => ⟨?_, fun a => ⟨?_, fun h => ⟨⟨a.obj, a.arrow, h⟩, rfl⟩⟩, fun s t => ⟨?_, ?_⟩⟩,
    fun f => ⟨rfl, rfl⟩, fun _ _ _ => Equalisers.cancelRight⟩
  · rintro ⟨V, k, hk⟩ ⟨W, l, hl⟩ same
    cases same
    rfl
  · rintro ⟨s, rfl⟩
    exact s.fork
  · intro x y same
    exact Subtype.ext (congrArg Subtype.val same)
  · exact fun x => ⟨⟨x.1, x.2⟩, rfl⟩

/-! ### cat.limits.familiar -/

section
variable {J : Type w} [Quiver.{t} J]

/-- The vertex of a cone, and the arrow of a map of cones. -/
def vertexFunctor (D : Diagram J C) : ConeOver D ⥤ C where
  obj c := c.vertex
  map x := x.1

/-- Over the empty diagram every object is a cone, and every arrow is a map of cones. -/
def bareCone [IsEmpty J] (D : Diagram J C) : C ⥤ ConeOver D where
  obj V := ⟨V, fun j => isEmptyElim j, fun {i} => isEmptyElim i⟩
  map x := ⟨x, fun j => isEmptyElim j⟩

/-- cat.limits.familiar.proof step 1. No index. -/
theorem noIndex [IsEmpty J] (D : Diagram J C) :
    bareCone D ⋙ vertexFunctor D = 𝟭 C ∧ vertexFunctor D ⋙ bareCone D = 𝟭 _ ∧
    ∀ {L : C} (l : ∀ j, L ⟶ D.obj j), Limit D l ↔ Terminal L := by
  have same (c : ConeOver D) : (vertexFunctor D ⋙ bareCone D).obj c = c :=
    sameCone rfl fun j => isEmptyElim j
  refine ⟨rfl, CategoryTheory.Functor.hext same fun c d x => sameMap (same c) (same d) _ _ HEq.rfl,
    fun {L} l => ⟨fun h V => ?_, fun h => ⟨fun {i} => isEmptyElim i, fun V a _ => ?_⟩⟩⟩
  · obtain ⟨x, _, only⟩ := h.mediate V (fun j => isEmptyElim j) fun {i} => isEmptyElim i
    exact ⟨x, fun y => only y fun j => isEmptyElim j⟩
  · obtain ⟨x, only⟩ := h V
    exact ⟨x, fun j => isEmptyElim j, fun y _ => only y⟩

/-- cat.limits.familiar.proof step 2. No edges, and any collection of indices. -/
theorem noEdge [∀ i j : J, IsEmpty (i ⟶ j)] (D : Diagram J C) :
    (∀ {V : C} (a : ∀ j, V ⟶ D.obj j), Cone D a) ∧
    ∀ {L : C} (l : ∀ j, L ⟶ D.obj j), Limit D l ↔ FamilyProduct l := by
  have cone {V : C} (a : ∀ j, V ⟶ D.obj j) : Cone D a := fun e => isEmptyElim e
  exact ⟨cone, fun l => ⟨fun h S a => h.mediate S a (cone a),
    fun h => ⟨cone l, fun S a _ => h S a⟩⟩⟩

end

instance (i j : Two) : IsEmpty (i ⟶ j) := inferInstanceAs (IsEmpty Empty)

/-- Wedges are cones over two objects. -/
def wedgeToCone (X Y : C) : Wedge X Y ⥤ ConeOver (two X Y) where
  obj s := ⟨s.vertex, twoLegs s.left s.right, fun e => isEmptyElim e⟩
  map x := ⟨x.1, fun | .fst => x.2.1 | .snd => x.2.2⟩

/-- Cones over two objects are wedges. -/
def coneToWedge (X Y : C) : ConeOver (two X Y) ⥤ Wedge X Y where
  obj c := ⟨c.vertex, c.leg .fst, c.leg .snd⟩
  map x := ⟨x.1, x.2 .fst, x.2 .snd⟩

/-- cat.limits.wedge-category. The category of wedges is the category of cones over two objects. -/
theorem wedgesAreCones (X Y : C) :
    wedgeToCone X Y ⋙ coneToWedge X Y = 𝟭 _ ∧ coneToWedge X Y ⋙ wedgeToCone X Y = 𝟭 _ := by
  have same (c : ConeOver (two X Y)) : (coneToWedge X Y ⋙ wedgeToCone X Y).obj c = c :=
    sameCone rfl fun | .fst => HEq.rfl | .snd => HEq.rfl
  exact ⟨rfl, CategoryTheory.Functor.hext same
    fun c d x => sameMap (same c) (same d) _ _ HEq.rfl⟩

/-- A family over two indices is a pair of arrows. -/
theorem twoProduct {X Y P : C} (p : P ⟶ X) (q : P ⟶ Y) :
    FamilyProduct (twoLegs p q) ↔ Product p q := by
  constructor
  · intro h S a b
    obtain ⟨x, hx, only⟩ := h S (twoLegs a b)
    exact ⟨x, ⟨hx .fst, hx .snd⟩, fun y hy => only y fun | .fst => hy.1 | .snd => hy.2⟩
  · intro h S a
    obtain ⟨x, hx, only⟩ := h S (a .fst) (a .snd)
    exact ⟨x, fun | .fst => hx.1 | .snd => hx.2, fun y hy => only y ⟨hy .fst, hy .snd⟩⟩

/-- cat.limits.familiar.proof step 2, two indices. -/
theorem twoObjects {X Y P : C} (p : P ⟶ X) (q : P ⟶ Y) :
    (Limit (two X Y) (twoLegs p q) ↔ Product p q) ∧
    (Product p q ↔ Terminal (⟨P, p, q⟩ : Wedge X Y)) := by
  have limit : Limit (two X Y) (twoLegs p q) ↔ Product p q :=
    ((noEdge (two X Y)).2 _).trans (twoProduct p q)
  refine ⟨limit, limit.symm.trans ?_⟩
  -- Limits are the terminal cones, and cones are wedges.
  refine (limit_iff_terminal ((wedgeToCone X Y).obj ⟨P, p, q⟩)).trans ?_
  constructor
  · intro h s
    obtain ⟨x, only⟩ := h ((wedgeToCone X Y).obj s)
    exact ⟨(coneToWedge X Y).map x, fun y => congrArg (coneToWedge X Y).map
      (only ((wedgeToCone X Y).map y))⟩
  · intro h c
    obtain ⟨x, only⟩ := h ((coneToWedge X Y).obj c)
    refine ⟨⟨x.1, fun | .fst => x.2.1 | .snd => x.2.2⟩, fun y => ?_⟩
    have same := congrArg Subtype.val (only ((coneToWedge X Y).map y))
    exact Subtype.ext same

/-- A collection of indices without edges. -/
def Points (J : Type w) : Type w := J

instance (J : Type w) : Quiver.{0} (Points J) := ⟨fun _ _ => Empty⟩

instance (J : Type w) (i j : Points J) : IsEmpty (i ⟶ j) := inferInstanceAs (IsEmpty Empty)

/-- A family of objects as a diagram without edges. -/
def family {J : Type w} (X : J → C) : Diagram (Points J) C where
  obj := X
  map e := nomatch e

/-- cat.limits.familiar.proof step 3. The equations of a cone over a parallel pair. -/
theorem parCone {X Y W : C} (f g : X ⟶ Y) (a : ∀ j, W ⟶ (par f g).obj j) :
    Cone (par f g) a ↔ (a .source : W ⟶ X) ≫ f = a .target ∧ (a .source : W ⟶ X) ≫ g = a .target := by
  constructor
  · intro h
    exact ⟨h ParEdge.f, h ParEdge.g⟩
  · rintro ⟨hf, hg⟩ i j (_ | _)
    · exact hf
    · exact hg

/-- cat.limits.familiar.proof step 3. Leave out the second leg. -/
def coneToFork {X Y : C} (f g : X ⟶ Y) : ConeOver (par f g) ⥤ Fork f g where
  obj c := ⟨c.vertex, c.leg .source,
    (((parCone f g c.leg).mp c.comm).1).trans ((parCone f g c.leg).mp c.comm).2.symm⟩
  map x := ⟨x.1, x.2 .source⟩

/-- cat.limits.familiar.proof steps 3 and 4. Add the second leg. It puts no condition on a map. -/
def forkToCone {X Y : C} (f g : X ⟶ Y) : Fork f g ⥤ ConeOver (par f g) where
  obj s := ⟨s.vertex, parLegs f g s.arrow (s.arrow ≫ f), by
    rw [parCone]
    exact ⟨rfl, s.fork.symm⟩⟩
  map {s t} x := ⟨x.1, fun
    | .source => x.2
    | .target => by
      calc
        x.1 ≫ (t.arrow ≫ f) = (x.1 ≫ t.arrow) ≫ f := (Category.assoc _ _ _).symm
        _ = s.arrow ≫ f := by rw [x.2]⟩

/-- cat.limits.familiar.proof steps 3 and 4. The two categories are isomorphic. -/
theorem forksAreCones {X Y : C} (f g : X ⟶ Y) :
    forkToCone f g ⋙ coneToFork f g = 𝟭 _ ∧ coneToFork f g ⋙ forkToCone f g = 𝟭 _ := by
  have same (c : ConeOver (par f g)) : (coneToFork f g ⋙ forkToCone f g).obj c = c :=
    sameCone rfl fun
      | .source => HEq.rfl
      | .target => heq_of_eq ((parCone f g c.leg).mp c.comm).1
  exact ⟨rfl, CategoryTheory.Functor.hext same
    fun c d x => sameMap (same c) (same d) _ _ HEq.rfl⟩

/-- cat.limits.familiar.proof step 5. -/
theorem parallelPair {X Y E : C} (f g : X ⟶ Y) (e : E ⟶ X) :
    (Limit (par f g) (parLegs f g e (e ≫ f)) ↔ ∃ h, Terminal (⟨E, e, h⟩ : Fork f g)) ∧
    ((∃ h, Terminal (⟨E, e, h⟩ : Fork f g)) ↔ Equaliser e f g) := by
  constructor
  · -- Terminal cones and terminal forks.
    constructor
    · intro h
      have fork : e ≫ f = e ≫ g := ((parCone f g _).mp h.cone).2.symm
      have terminal := (limit_iff_terminal ((forkToCone f g).obj ⟨E, e, fork⟩)).mp h
      refine ⟨fork, fun s => ?_⟩
      obtain ⟨x, only⟩ := terminal ((forkToCone f g).obj s)
      exact ⟨(coneToFork f g).map x, fun y => congrArg (coneToFork f g).map
        (only ((forkToCone f g).map y))⟩
    · rintro ⟨fork, terminal⟩
      refine (limit_iff_terminal ((forkToCone f g).obj ⟨E, e, fork⟩)).mpr fun c => ?_
      obtain ⟨x, only⟩ := terminal ((coneToFork f g).obj c)
      have same : (forkToCone f g).obj ((coneToFork f g).obj c) = c :=
        congrArg (fun F : ConeOver (par f g) ⥤ ConeOver (par f g) => F.obj c)
          (forksAreCones f g).2
      rw [← same]
      exact ⟨(forkToCone f g).map x, fun y => congrArg (forkToCone f g).map
        (only ((coneToFork f g).map y))⟩
  · -- A terminal fork is an equaliser, word for word.
    constructor
    · rintro ⟨fork, terminal⟩
      refine ⟨fork, fun S k hk => ?_⟩
      obtain ⟨x, only⟩ := terminal ⟨S, k, hk⟩
      exact ⟨x.1, x.2, fun y hy => congrArg Subtype.val (only ⟨y, hy⟩)⟩
    · intro h
      refine ⟨h.fork, fun s => ?_⟩
      obtain ⟨x, hx, only⟩ := h.mediate s.vertex s.arrow s.fork
      exact ⟨⟨x, hx⟩, fun y => Subtype.ext (only y.1 y.2)⟩

/-- cat.limits.familiar.proof, clauses 1 to 3. -/
theorem familiar :
    (∀ {J : Type w} [Quiver.{t} J] [IsEmpty J] (D : Diagram J C),
      (bareCone D ⋙ vertexFunctor D = 𝟭 C ∧ vertexFunctor D ⋙ bareCone D = 𝟭 _) ∧
      ∀ {L : C} (l : ∀ j, L ⟶ D.obj j), Limit D l ↔ Terminal L) ∧
    ((∀ {J : Type w} [Quiver.{t} J] [∀ i j : J, IsEmpty (i ⟶ j)] (D : Diagram J C) {L : C}
        (l : ∀ j, L ⟶ D.obj j), Cone D l ∧ (Limit D l ↔ FamilyProduct l)) ∧
      (∀ {X Y P : C} (p : P ⟶ X) (q : P ⟶ Y), (Limit (two X Y) (twoLegs p q) ↔ Product p q) ∧
        (Product p q ↔ Terminal (⟨P, p, q⟩ : Wedge X Y))) ∧
      ∀ {X₁ X₂ X₃ P : C} (p₁ : P ⟶ X₁) (p₂ : P ⟶ X₂) (p₃ : P ⟶ X₃),
        Limit (family ![X₁, X₂, X₃]) (fun i : Fin 3 => match i with | 0 => p₁ | 1 => p₂ | 2 => p₃) ↔
          ∀ (S : C) (a₁ : S ⟶ X₁) (a₂ : S ⟶ X₂) (a₃ : S ⟶ X₃),
            ∃! x : S ⟶ P, x ≫ p₁ = a₁ ∧ x ≫ p₂ = a₂ ∧ x ≫ p₃ = a₃) ∧
    (∀ {X Y : C} (f g : X ⟶ Y),
      (∀ {W : C} (a : ∀ j, W ⟶ (par f g).obj j), Cone (par f g) a ↔
        (a .source : W ⟶ X) ≫ f = a .target ∧ (a .source : W ⟶ X) ≫ g = a .target) ∧
      (forkToCone f g ⋙ coneToFork f g = 𝟭 _ ∧ coneToFork f g ⋙ forkToCone f g = 𝟭 _) ∧
      ∀ {E : C} (e : E ⟶ X),
        (Limit (par f g) (parLegs f g e (e ≫ f)) ↔ Equaliser e f g) ∧
        (Equaliser e f g ↔ ∃ h, Terminal (⟨E, e, h⟩ : Fork f g))) := by
  refine ⟨fun D => ⟨⟨(noIndex D).1, (noIndex D).2.1⟩, (noIndex D).2.2⟩,
    ⟨fun D L l => ⟨(noEdge D).1 l, (noEdge D).2 l⟩, twoObjects, fun {X₁ X₂ X₃ P} p₁ p₂ p₃ => ?_⟩,
    fun f g => ⟨parCone f g, forksAreCones f g, fun e => ?_⟩⟩
  · exact ((noEdge (family ![X₁, X₂, X₃])).2 _).trans (FiniteProducts.triple_iff p₁ p₂ p₃)
  · obtain ⟨one, two⟩ := parallelPair f g e
    exact ⟨one.trans two, two.symm⟩

/-- cat.limits.cone-category, the examples. With one index and no edge the category of cones is the
slice category. -/
def coneToSlice (X : C) : ConeOver (family fun _ : PUnit.{w+1} => X) ⥤ Slice X where
  obj c := ⟨c.vertex, c.leg PUnit.unit⟩
  map x := ⟨x.1, x.2 PUnit.unit⟩

def sliceToCone (X : C) : Slice X ⥤ ConeOver (family fun _ : PUnit.{w+1} => X) where
  obj s := ⟨s.obj, fun _ => s.arrow, fun e => isEmptyElim e⟩
  map x := ⟨x.1, fun _ => x.2⟩

theorem oneIndex (X : C) : sliceToCone.{v, u, w} X ⋙ coneToSlice X = 𝟭 _ ∧
    coneToSlice.{v, u, w} X ⋙ sliceToCone X = 𝟭 _ := by
  have same (c : ConeOver (family fun _ : PUnit.{w+1} => X)) :
      (coneToSlice X ⋙ sliceToCone X).obj c = c := sameCone rfl fun _ => HEq.rfl
  exact ⟨rfl, CategoryTheory.Functor.hext same
    fun c d x => sameMap (same c) (same d) _ _ HEq.rfl⟩

/-! ### Uniqueness of products and equalisers -/

/-- cat.products.comparison.proof-terminal. -/
theorem productsTerminal {X Y P Q : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {q₁ : Q ⟶ X} {q₂ : Q ⟶ Y}
    (hP : Product p₁ p₂) (hQ : Product q₁ q₂) :
    (∃! i : P ≅ Q, i.hom ≫ q₁ = p₁ ∧ i.hom ≫ q₂ = p₂) ∧
    ∃ i : P ≅ Q, ∀ x : P ⟶ Q, x ≫ q₁ = p₁ → x ≫ q₂ = p₂ → x = i.hom := by
  -- Step 1. Both products are terminal wedges.
  have terminalP := (twoObjects p₁ p₂).2.mp hP
  have terminalQ := (twoObjects q₁ q₂).2.mp hQ
  -- Step 2. Terminal objects are unique.
  obtain ⟨i, only⟩ := (terminalIso terminalP terminalQ).2
  -- Step 3. An inverse among wedges is an inverse in `C`.
  let k : P ≅ Q := ⟨i.hom.1, i.inv.1, congrArg Subtype.val i.hom_inv_id,
    congrArg Subtype.val i.inv_hom_id⟩
  have one (x : P ⟶ Q) (h₁ : x ≫ q₁ = p₁) (h₂ : x ≫ q₂ = p₂) : x = k.hom :=
    congrArg Subtype.val (only ⟨x, h₁, h₂⟩)
  exact ⟨⟨k, i.hom.2, fun k' h => Iso.ext (one k'.hom h.1 h.2)⟩, k, one⟩

/-- cat.products.copy.proof. The pairing for the copy is the old pairing followed by the inverse. -/
theorem productCopy {X Y P P' : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {p₁' : P' ⟶ X} {p₂' : P' ⟶ Y}
    (h : Product p₁ p₂) {o : P' ⟶ P} (h₁ : p₁' = o ≫ p₁) (h₂ : p₂' = o ≫ p₂) (iso : IsIso o) :
    Product p₁' p₂' ∧ ∃ o' : P ⟶ P', Inverse o o' ∧
      ∀ {S : C} (a : S ⟶ X) (b : S ⟶ Y) (x : S ⟶ P), x ≫ p₁ = a → x ≫ p₂ = b →
        (x ≫ o') ≫ p₁' = a ∧ (x ≫ o') ≫ p₂' = b := by
  obtain ⟨o', inv⟩ := (isIso_iff o).mp iso
  -- Step 1. Existence.
  have exist {S : C} (a : S ⟶ X) (b : S ⟶ Y) (x : S ⟶ P) (ha : x ≫ p₁ = a) (hb : x ≫ p₂ = b) :
      (x ≫ o') ≫ p₁' = a ∧ (x ≫ o') ≫ p₂' = b := by
    constructor
    · calc
        (x ≫ o') ≫ p₁' = x ≫ (o' ≫ o) ≫ p₁ := by rw [h₁]; simp only [Category.assoc]
        _ = x ≫ p₁ := by rw [inv.2, Category.id_comp]
        _ = a := ha
    · calc
        (x ≫ o') ≫ p₂' = x ≫ (o' ≫ o) ≫ p₂ := by rw [h₂]; simp only [Category.assoc]
        _ = x ≫ p₂ := by rw [inv.2, Category.id_comp]
        _ = b := hb
  refine ⟨fun S a b => ?_, o', inv, exist⟩
  obtain ⟨x, ⟨ha, hb⟩, only⟩ := h S a b
  refine ⟨x ≫ o', exist a b x ha hb, fun y hy => ?_⟩
  -- Step 2. Uniqueness.
  have same : y ≫ o = x := only _
    ⟨by rw [Category.assoc, ← h₁]; exact hy.1, by rw [Category.assoc, ← h₂]; exact hy.2⟩
  calc
    y = y ≫ (o ≫ o') := by rw [inv.1, Category.comp_id]
    _ = (y ≫ o) ≫ o' := (Category.assoc _ _ _).symm
    _ = x ≫ o' := by rw [same]

/-- cat.equalisers.unique.proof step 1. -/
theorem equaliserSelf {X Y E : C} {f g : X ⟶ Y} {e : E ⟶ X} (h : Equaliser e f g) (r : E ⟶ E)
    (hr : r ≫ e = e) : r = 𝟙 E :=
  (h.mediate E e h.fork).unique hr (Category.id_comp e)

/-- cat.equalisers.unique.proof. -/
theorem equaliserUnique {X Y E E' : C} {f g : X ⟶ Y} {e : E ⟶ X} {e' : E' ⟶ X}
    (h : Equaliser e f g) (h' : Equaliser e' f g) :
    ∃ (x : E ⟶ E') (y : E' ⟶ E), x ≫ e' = e ∧ y ≫ e = e' ∧ Inverse x y ∧
      ∀ x' : E ⟶ E', x' ≫ e' = e → x' = x := by
  -- Step 2. One arrow each way.
  obtain ⟨x, hx, only⟩ := h'.mediate E e h.fork
  obtain ⟨y, hy, _⟩ := h.mediate E' e' h'.fork
  -- Step 3. The round trips.
  have first : (x ≫ y) ≫ e = e := by rw [Category.assoc, hy, hx]
  have second : (y ≫ x) ≫ e' = e' := by rw [Category.assoc, hx, hy]
  exact ⟨x, y, hx, hy, ⟨equaliserSelf h _ first, equaliserSelf h' _ second⟩, only⟩

/-- cat.equalisers.unique.proof-terminal. -/
theorem equaliserTerminal {X Y E E' : C} {f g : X ⟶ Y} {e : E ⟶ X} {e' : E' ⟶ X}
    (h : Equaliser e f g) (h' : Equaliser e' f g) :
    ∃ x : E ⟶ E', x ≫ e' = e ∧ IsIso x ∧ ∀ x' : E ⟶ E', x' ≫ e' = e → x' = x := by
  -- Step 1. Terminal forks.
  obtain ⟨_, terminal⟩ := (parallelPair f g e).2.mpr h
  obtain ⟨_, terminal'⟩ := (parallelPair f g e').2.mpr h'
  -- Step 2. Uniqueness.
  obtain ⟨i, only⟩ := (terminalIso terminal terminal').2
  -- Step 3. Back to `C`.
  exact ⟨i.hom.1, i.hom.2, (isIso_iff _).mpr ⟨i.inv.1, congrArg Subtype.val i.hom_inv_id,
    congrArg Subtype.val i.inv_hom_id⟩, fun x' hx' => congrArg Subtype.val (only ⟨x', hx'⟩)⟩

/-! ### cat.limits.familiar-dual -/

/-- cat.limits.familiar-dual.proof-by-duality step 3. Products of the reversed family. -/
theorem reversedFamily {J : Type w} [Quiver.{t} J] {D : Diagram J C} {L : C}
    (l : ∀ j, D.obj j ⟶ L) : FamilyProduct (star l) ↔ FamilyCoproduct l := by
  rw [FiniteProducts.dictionary]
  constructor
  · intro h S a
    obtain ⟨x, hx, only⟩ := h S fun j => a j.unop
    exact ⟨x, fun j => hx (op j), fun y hy => only y fun j => hy j.unop⟩
  · intro h S a
    obtain ⟨x, hx, only⟩ := h S fun j => a (op j)
    exact ⟨x, fun j => hx j.unop, fun y hy => only y fun j => hy (op j)⟩

theorem twoCoproduct {X Y P : C} (i : X ⟶ P) (j : Y ⟶ P) :
    FamilyCoproduct (twoColegs i j) ↔ Coproduct i j := by
  constructor
  · intro h S a b
    obtain ⟨x, hx, only⟩ := h S (twoColegs a b)
    exact ⟨x, ⟨hx .fst, hx .snd⟩, fun y hy => only y fun | .fst => hy.1 | .snd => hy.2⟩
  · intro h S a
    obtain ⟨x, hx, only⟩ := h S (a .fst) (a .snd)
    exact ⟨x, fun | .fst => hx.1 | .snd => hx.2, fun y hy => only y ⟨hy .fst, hy .snd⟩⟩

/-- cat.limits.familiar-dual.proof-by-duality step 4. Cones over the reversed pair are cones over the
pair `f.op`, `g.op`, whose source is `Y`. -/
theorem reversedPairCone {X Y : C} {f g : X ⟶ Y} {W : Cᵒᵖ}
    (a : ∀ j, W ⟶ (reverse (par f g)).obj j) :
    Cone (reverse (par f g)) a ↔
      Cone (par f.op g.op) (parLegs f.op g.op (a (op .target)) (a (op .source))) := by
  rw [parCone]
  constructor
  · intro h
    exact ⟨h (Quiver.Hom.op (ParEdge.f : Par.source ⟶ Par.target)),
      h (Quiver.Hom.op (ParEdge.g : Par.source ⟶ Par.target))⟩
  · rintro ⟨hf, hg⟩ ⟨i⟩ ⟨j⟩ ⟨_ | _⟩
    · exact hf
    · exact hg

theorem reversedPair {X Y : C} {f g : X ⟶ Y} {L : Cᵒᵖ} (l : ∀ j, L ⟶ (reverse (par f g)).obj j) :
    Limit (reverse (par f g)) l ↔
      Limit (par f.op g.op) (parLegs f.op g.op (l (op .target)) (l (op .source))) := by
  constructor
  · intro h
    refine ⟨fun {i j} e => (reversedPairCone l).mp h.cone e, fun S a ha => ?_⟩
    obtain ⟨x, hx, only⟩ := h.mediate S
      (fun | ⟨.source⟩ => a .target | ⟨.target⟩ => a .source) (by
        rw [reversedPairCone, parCone]
        exact (parCone _ _ a).mp ha)
    exact ⟨x, fun | .source => hx (op .target) | .target => hx (op .source),
      fun y hy => only y fun | ⟨.source⟩ => hy .target | ⟨.target⟩ => hy .source⟩
  · intro h
    refine ⟨fun {i j} e => (reversedPairCone l).mpr h.cone e, fun S a ha => ?_⟩
    obtain ⟨x, hx, only⟩ := h.mediate S _ ((reversedPairCone a).mp ha)
    exact ⟨x, fun | ⟨.source⟩ => hx .target | ⟨.target⟩ => hx .source,
      fun y hy => only y fun | .source => hy (op .target) | .target => hy (op .source)⟩

/-- cat.limits.familiar-dual.proof-by-duality step 3. The reversed diagram has no edges either. -/
theorem noEdgeDual {J : Type w} [Quiver.{t} J] [∀ i j : J, IsEmpty (i ⟶ j)] (D : Diagram J C) {L : C}
    (l : ∀ j, D.obj j ⟶ L) : Cocone D l ∧ (Colimit D l ↔ FamilyCoproduct l) := by
  have empty (i j : Jᵒᵖ) : IsEmpty (i ⟶ j) := ⟨fun e => isEmptyElim e.unop⟩
  refine ⟨fun e => isEmptyElim e, ?_⟩
  rw [colimit_iff, (noEdge (reverse D)).2, reversedFamily]

/-- cat.limits.familiar-dual.proof-by-duality, clauses 1 to 3. -/
theorem familiarDual :
    (∀ {J : Type w} [Quiver.{t} J] [IsEmpty J] (D : Diagram J C) {L : C} (l : ∀ j, D.obj j ⟶ L),
      Cocone D l ∧ (Colimit D l ↔ Initial L)) ∧
    ((∀ {J : Type w} [Quiver.{t} J] [∀ i j : J, IsEmpty (i ⟶ j)] (D : Diagram J C) {L : C}
        (l : ∀ j, D.obj j ⟶ L), Cocone D l ∧ (Colimit D l ↔ FamilyCoproduct l)) ∧
      ∀ {X Y P : C} (i : X ⟶ P) (j : Y ⟶ P),
        Colimit (two X Y) (twoColegs i j) ↔ Coproduct i j) ∧
    (∀ {X Y : C} (f g : X ⟶ Y),
      (∀ {Z : C} (l : X ⟶ Z) (k : Y ⟶ Z), Cocone (par f g) (parColegs f g l k) ↔
        f ≫ k = l ∧ g ≫ k = l) ∧
      ∀ {Q : C} (q : Y ⟶ Q),
        Colimit (par f g) (parColegs f g (f ≫ q) q) ↔ Coequaliser f g q) := by
  refine ⟨fun {J} _ _ D L l => ⟨fun {i} => isEmptyElim i, ?_⟩, ⟨noEdgeDual, fun {X Y P} i j => ?_⟩,
    fun {X Y} f g => ⟨fun {Z} l k => ?_, fun {Q} q => ?_⟩⟩
  · -- Step 2. The reversed diagram is empty.
    have empty : IsEmpty Jᵒᵖ := ⟨fun j => isEmptyElim j.unop⟩
    rw [colimit_iff, (noIndex (reverse D)).2.2, (FormalDuality.endNotions L).1]
  · exact (noEdgeDual (two X Y) (twoColegs i j)).2.trans (twoCoproduct i j)
  · -- Step 4. Cocones are cones over the reversed pair.
    rw [cocone_iff, reversedPairCone, parCone]
    exact ⟨fun h => ⟨congrArg Quiver.Hom.unop h.1, congrArg Quiver.Hom.unop h.2⟩,
      fun h => ⟨congrArg Quiver.Hom.op h.1, congrArg Quiver.Hom.op h.2⟩⟩
  · -- Step 4. An equaliser in the opposite category is a coequaliser.
    rw [colimit_iff, reversedPair, Coequalisers.definition.{u, v, 0, 0}.1 f g q]
    exact (parallelPair f.op g.op q.op).1.trans (parallelPair f.op g.op q.op).2

/-! ### x.cat.limits.corners -/

/-- A corner from `X` and `Y`. -/
structure Corner (X Y : C) where
  vertex : C
  left : X ⟶ vertex
  right : Y ⟶ vertex

/-- x.cat.limits.corners.solution (a). -/
instance cornerCategory (X Y : C) : Category (Corner X Y) where
  Hom s s' := {x : s.vertex ⟶ s'.vertex // s.left ≫ x = s'.left ∧ s.right ≫ x = s'.right}
  id s := ⟨𝟙 s.vertex, Category.comp_id _, Category.comp_id _⟩
  comp x y := ⟨x.1 ≫ y.1, by rw [← Category.assoc, x.2.1, y.2.1],
    by rw [← Category.assoc, x.2.2, y.2.2]⟩
  id_comp x := Subtype.ext (Category.id_comp x.1)
  comp_id x := Subtype.ext (Category.comp_id x.1)
  assoc x y z := Subtype.ext (Category.assoc x.1 y.1 z.1)

/-- x.cat.limits.corners.solution (c). A corner is a wedge in the opposite category, and arrows turn
round. -/
def cornerToWedge (X Y : C) : Corner X Y ⥤ (Wedge (op X) (op Y))ᵒᵖ where
  obj s := op ⟨op s.vertex, s.left.op, s.right.op⟩
  map x := Quiver.Hom.op ⟨x.1.op, congrArg Quiver.Hom.op x.2.1, congrArg Quiver.Hom.op x.2.2⟩

def wedgeToCorner (X Y : C) : (Wedge (op X) (op Y))ᵒᵖ ⥤ Corner X Y where
  obj s := ⟨s.unop.vertex.unop, s.unop.left.unop, s.unop.right.unop⟩
  map x := ⟨x.unop.1.unop, congrArg Quiver.Hom.unop x.unop.2.1, congrArg Quiver.Hom.unop x.unop.2.2⟩

/-- x.cat.limits.corners.solution, parts (a) to (c). -/
theorem corners (X Y : C) :
    ((∀ s : Corner X Y, (𝟙 s : s ⟶ s).1 = 𝟙 s.vertex) ∧
      ∀ {s s' s'' : Corner X Y} (x : s ⟶ s') (y : s' ⟶ s''), (x ≫ y).1 = x.1 ≫ y.1) ∧
    (∀ {P : C} (i : X ⟶ P) (j : Y ⟶ P), Initial (⟨P, i, j⟩ : Corner X Y) ↔ Coproduct i j) ∧
    (cornerToWedge X Y ⋙ wedgeToCorner X Y = 𝟭 _ ∧ wedgeToCorner X Y ⋙ cornerToWedge X Y = 𝟭 _) ∧
    (∀ {P : C} (i : X ⟶ P) (j : Y ⟶ P),
      (Terminal (⟨op P, i.op, j.op⟩ : Wedge (op X) (op Y)) ↔ Product i.op j.op) ∧
      (Product i.op j.op ↔ Coproduct i j)) := by
  have initial {P : C} (i : X ⟶ P) (j : Y ⟶ P) :
      Initial (⟨P, i, j⟩ : Corner X Y) ↔ Coproduct i j := by
    constructor
    · intro h S a b
      obtain ⟨x, only⟩ := h ⟨S, a, b⟩
      exact ⟨x.1, x.2, fun y hy => congrArg Subtype.val (only ⟨y, hy⟩)⟩
    · intro h s
      obtain ⟨x, hx, only⟩ := h s.vertex s.left s.right
      exact ⟨⟨x, hx⟩, fun y => Subtype.ext (only y.1 y.2)⟩
  refine ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, initial, ⟨rfl, rfl⟩, fun {P} i j =>
    ⟨(twoObjects i.op j.op).2.symm, ?_⟩⟩
  constructor
  · intro h S a b
    obtain ⟨x, hx, only⟩ := h (op S) a.op b.op
    exact ⟨x.unop, ⟨congrArg Quiver.Hom.unop hx.1, congrArg Quiver.Hom.unop hx.2⟩, fun y hy =>
      congrArg Quiver.Hom.unop (only y.op ⟨congrArg Quiver.Hom.op hy.1, congrArg Quiver.Hom.op hy.2⟩)⟩
  · intro h S a b
    obtain ⟨x, hx, only⟩ := h S.unop a.unop b.unop
    exact ⟨x.op, ⟨congrArg Quiver.Hom.op hx.1, congrArg Quiver.Hom.op hx.2⟩, fun y hy =>
      congrArg Quiver.Hom.op (only y.unop
        ⟨congrArg Quiver.Hom.unop hy.1, congrArg Quiver.Hom.unop hy.2⟩)⟩

/-! ### x.cat.limits.recorded-ends -/

/-- x.cat.limits.recorded-ends.solution (b). An arrow of `C` with the two wedges it connects. -/
structure Recorded (X Y : C) where
  source : Wedge X Y
  target : Wedge X Y
  arrow : source.vertex ⟶ target.vertex
  through : source.Through target arrow

namespace Recorded
variable {X Y : C}

/-- The triple `(w, 1, w)`. -/
def identity (s : Wedge X Y) : Recorded X Y := ⟨s, s, 𝟙 s.vertex, s.through_id⟩

/-- The middle entry of the composite. The condition makes the middle wedges agree. -/
def followed {s s' s'' : Wedge X Y} (x : s.vertex ⟶ s'.vertex) (y : s'.vertex ⟶ s''.vertex)
    (hx : s.Through s' x) (hy : s'.Through s'' y) : Recorded X Y := ⟨s, s'', x ≫ y, hx.comp hy⟩

/-- A triple together with its place between two given wedges. -/
def Between (s s' : Wedge X Y) : Type (max u v) := {r : Recorded X Y // r.source = s ∧ r.target = s'}

/-- Make a triple from an arrow of the first definition. -/
def record {s s' : Wedge X Y} (x : {x : s.vertex ⟶ s'.vertex // s.Through s' x}) : Between s s' :=
  ⟨⟨s, s', x.1, x.2⟩, rfl, rfl⟩

/-- x.cat.limits.recorded-ends.solution (c). For two fixed wedges nothing is lost. -/
theorem record_bijective (s s' : Wedge X Y) : Function.Bijective (record (s := s) (s' := s')) := by
  constructor
  · intro x y same
    have inner : (⟨s, s', x.1, x.2⟩ : Recorded X Y) = ⟨s, s', y.1, y.2⟩ := congrArg Subtype.val same
    injection inner with _ _ h
    exact Subtype.ext h
  · rintro ⟨⟨_, _, x, hx⟩, rfl, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

end Recorded

/-- x.cat.limits.recorded-ends.solution (a). With the bare arrows, no arrow could be given one
source: the identity arrow of `S` starts at two different wedges. -/
theorem twoSources :
    ∃ s s' : Wedge (C := Type) Bool Bool, s ≠ s' ∧ s.vertex = PUnit ∧ s'.vertex = PUnit ∧
      s.Through s (𝟙 _) ∧ s'.Through s' (𝟙 _) ∧
      ¬∃ source : (∀ {S S' : Type}, (S ⟶ S') → Wedge (C := Type) Bool Bool),
        ∀ (w w' : Wedge (C := Type) Bool Bool) (x : w.vertex ⟶ w'.vertex),
          w.Through w' x → source x = w := by
  let zero : PUnit ⟶ Bool := ↾fun _ => false
  let one : PUnit ⟶ Bool := ↾fun _ => true
  have different : (⟨PUnit, zero, zero⟩ : Wedge (C := Type) Bool Bool) ≠ ⟨PUnit, one, one⟩ := by
    intro same
    injection same with _ h _
    exact Bool.false_ne_true (types_congr_hom h PUnit.unit)
  refine ⟨⟨PUnit, zero, zero⟩, ⟨PUnit, one, one⟩, different, rfl, rfl, Wedge.through_id _,
    Wedge.through_id _, ?_⟩
  rintro ⟨source, h⟩
  have first := h ⟨PUnit, zero, zero⟩ ⟨PUnit, zero, zero⟩ (𝟙 PUnit) (Wedge.through_id _)
  have second := h ⟨PUnit, one, one⟩ ⟨PUnit, one, one⟩ (𝟙 PUnit) (Wedge.through_id _)
  exact different (first.symm.trans second)

/-- x.cat.limits.recorded-ends.solution, parts (b) and (c). Part (a) is `twoSources`. -/
theorem recordedEnds (X Y : C) :
    -- (b) identities, composites and the laws of the triples
    ((∀ s : Wedge X Y, (Recorded.identity s).source = s ∧ (Recorded.identity s).target = s) ∧
      (∀ {s s' : Wedge X Y} (x : s.vertex ⟶ s'.vertex) (hx : s.Through s' x),
        Recorded.followed (𝟙 _) x s.through_id hx = ⟨s, s', x, hx⟩ ∧
        Recorded.followed x (𝟙 _) hx s'.through_id = ⟨s, s', x, hx⟩) ∧
      ∀ {s s' t t' : Wedge X Y} (x : s.vertex ⟶ s'.vertex) (y : s'.vertex ⟶ t.vertex)
        (z : t.vertex ⟶ t'.vertex) (hx : s.Through s' x) (hy : s'.Through t y) (hz : t.Through t' z),
        Recorded.followed (x ≫ y) z (hx.comp hy) hz = Recorded.followed x (y ≫ z) hx (hy.comp hz)) ∧
    -- (c) for fixed wedges the triples are the arrows of the first definition
    (∀ s s' : Wedge X Y, Function.Bijective (Recorded.record (s := s) (s' := s'))) ∧
    (∀ s' : Wedge X Y, (∀ s, ∃! _r : Recorded.Between s s', True) ↔
      ∀ s : Wedge X Y, ∃! x : s.vertex ⟶ s'.vertex, s.Through s' x) ∧
    (∀ {s s' : Wedge X Y} (x : s.vertex ⟶ s'.vertex) (hx : s.Through s' x)
      (y : s'.vertex ⟶ s.vertex), (Inverse x y → s'.Through s y) ∧
      ((∃ hy : s'.Through s y, Recorded.followed x y hx hy = Recorded.identity s ∧
        Recorded.followed y x hy hx = Recorded.identity s') ↔ Inverse x y)) := by
  have equal {s s' : Wedge X Y} {x y : s.vertex ⟶ s'.vertex} (hx : s.Through s' x)
      (hy : s.Through s' y) : (⟨s, s', x, hx⟩ : Recorded X Y) = ⟨s, s', y, hy⟩ ↔ x = y := by
    constructor
    · intro same
      injection same
    · rintro rfl
      rfl
  refine ⟨⟨fun _ => ⟨rfl, rfl⟩, fun x hx => ⟨(equal _ _).mpr (Category.id_comp x),
    (equal _ _).mpr (Category.comp_id x)⟩, fun x y z _ _ _ => (equal _ _).mpr (Category.assoc x y z)⟩,
    Recorded.record_bijective, fun s' => ?_, fun {s s'} x hx y => ?_⟩
  · refine forall_congr' fun s => ⟨?_, ?_⟩
    · rintro ⟨r, _, only⟩
      obtain ⟨x, rfl⟩ := (Recorded.record_bijective s s').2 r
      exact ⟨x.1, x.2, fun y hy => congrArg Subtype.val
        ((Recorded.record_bijective s s').1 (only (Recorded.record ⟨y, hy⟩) trivial))⟩
    · rintro ⟨x, hx, only⟩
      refine ⟨Recorded.record ⟨x, hx⟩, trivial, fun r _ => ?_⟩
      obtain ⟨y, rfl⟩ := (Recorded.record_bijective s s').2 r
      exact congrArg Recorded.record (Subtype.ext (only y.1 y.2))
  · have back (inv : Inverse x y) : s'.Through s y := by
      constructor
      · rw [← hx.1, ← Category.assoc, inv.2, Category.id_comp]
      · rw [← hx.2, ← Category.assoc, inv.2, Category.id_comp]
    refine ⟨back, ?_, fun inv => ⟨back inv, (equal _ _).mpr inv.1, (equal _ _).mpr inv.2⟩⟩
    rintro ⟨hy, one, two⟩
    exact ⟨(equal _ _).mp one, (equal _ _).mp two⟩

end

/-! ### The examples in sets -/

/-- The set of pairs with its two projections is a product in the category of sets. -/
theorem pairs (A B : Type u) : Product (C := Type u) (X := A) (Y := B) (P := A × B)
    (↾Prod.fst) (↾Prod.snd) := by
  intro S a b
  refine ⟨↾fun x => (a x, b x), ⟨rfl, rfl⟩, ?_⟩
  rintro y ⟨rfl, rfl⟩
  rfl

/-- cat.limits.unique, the last remark. The product of the set of two elements with itself has an
isomorphism to itself that exchanges the legs. -/
theorem exchange : ∃ (p q : (Bool × Bool : Type) ⟶ Bool) (s : (Bool × Bool : Type) ⟶ (Bool × Bool : Type)),
    (∀ x, p x = x.1 ∧ q x = x.2 ∧ s x = (x.2, x.1)) ∧ Limit (two (C := Type) Bool Bool) (twoLegs p q) ∧
    IsIso s ∧ s ≫ p = q ∧ s ≫ q = p ∧ s ≫ p ≠ p := by
  refine ⟨↾Prod.fst, ↾Prod.snd, ↾fun x => (x.2, x.1), fun _ => ⟨rfl, rfl, rfl⟩,
    (twoObjects _ _).1.mpr (pairs Bool Bool), (isIso_iff _).mpr ⟨↾fun x => (x.2, x.1), rfl, rfl⟩, rfl, rfl,
    fun same => ?_⟩
  exact Bool.false_ne_true (types_congr_hom same (true, false))

end Arche.Lessons.Category.FamiliarLimits

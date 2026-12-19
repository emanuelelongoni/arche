import Arche.Lessons.Category.FormalDuality
import Arche.Lessons.Category.SetQuotients
import Arche.Lessons.Category.TerminalObjects
import Arche.Lessons.Category.Universal

/-!
The category of cones, uniqueness of limits, and the dual statements (issue 499). In Lean, `f ≫ g` is
the prose `g ∘ f`. Diagrams, cones and limits are those of `Universal`: a diagram has an object for
each index and an arrow for each edge, and its shape is any quiver, the empty one included. The
collection of indices, the edges, the objects and the arrows lie in independent universes. Mathlib's
cones, limits and terminal objects are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.LimitCones

open CategoryTheory Opposite Arche.Lessons.Category.Universal IsomorphismRules

universe v u w t v' u'

/-! ### Two general facts -/

/-- Terminal objects are unique up to exactly one isomorphism, and it is the only arrow. This is
`SetQuotients.initialIso` read in the opposite category, as in the second proofs of uniqueness. -/
theorem terminalIso {A : Type u} [Category.{v} A] {S T : A} (hS : Terminal S) (hT : Terminal T) :
    (∃! _i : S ≅ T, True) ∧ ∃ i : S ≅ T, ∀ g : S ⟶ T, g = i.hom := by
  -- Terminal objects are the initial objects of the opposite category.
  have initial {X : A} (h : Terminal X) : SetQuotients.Initial (op X) := fun Y => by
    obtain ⟨f, only⟩ := (FormalDuality.endNotions X).2.mp h Y
    exact ⟨f, trivial, fun g _ => only g⟩
  obtain ⟨i, _, only⟩ := SetQuotients.initialIso (initial hT) (initial hS)
  refine ⟨⟨i.unop, trivial, fun k _ => ?_⟩, i.unop, fun g => TerminalObjects.sameInto hT _ _⟩
  have same : k.op = i := only k.op trivial
  exact Iso.ext (congrArg (fun m : op T ≅ op S => m.hom.unop) same)

section

variable {C : Type u} [Category.{v} C] {J : Type w} [Quiver.{t} J]

/-! ### cat.limits.cone-category -/

/-- cat.limits.cone. A cone over `D`: a vertex with legs that commute with every edge. -/
structure ConeOver (D : Diagram J C) where
  vertex : C
  leg : ∀ j, vertex ⟶ D.obj j
  comm : Cone D leg

/-- cat.limits.cone. The arrow `x` is a map of cones. -/
def IsMap {D : Diagram J C} (c d : ConeOver D) (x : c.vertex ⟶ d.vertex) : Prop :=
  ∀ j, x ≫ d.leg j = c.leg j

/-- cat.limits.cone-category.proof step 1, identities. -/
theorem identityMap {D : Diagram J C} (c : ConeOver D) : IsMap c c (𝟙 c.vertex) :=
  fun j => Category.id_comp (c.leg j)

/-- cat.limits.cone-category.proof step 1, composites. -/
theorem compositeMap {D : Diagram J C} {c d e : ConeOver D} {x : c.vertex ⟶ d.vertex}
    {y : d.vertex ⟶ e.vertex} (hx : IsMap c d x) (hy : IsMap d e y) : IsMap c e (x ≫ y) := by
  intro j
  calc
    (x ≫ y) ≫ e.leg j = x ≫ (y ≫ e.leg j) := Category.assoc _ _ _
    _ = x ≫ d.leg j := by rw [hy j]
    _ = c.leg j := hx j

/-- cat.limits.cone-category.proof step 2. The category of cones. Each arrow lies in the type of the
arrows between its two cones, so its ends are recorded. -/
instance coneCategory (D : Diagram J C) : Category (ConeOver D) where
  Hom c d := {x : c.vertex ⟶ d.vertex // IsMap c d x}
  id c := ⟨𝟙 c.vertex, identityMap c⟩
  comp x y := ⟨x.1 ≫ y.1, compositeMap x.2 y.2⟩
  id_comp x := Subtype.ext (Category.id_comp x.1)
  comp_id x := Subtype.ext (Category.comp_id x.1)
  assoc x y z := Subtype.ext (Category.assoc x.1 y.1 z.1)

/-- cat.limits.cone-category.proof step 3. A cone is a limit when it is terminal. -/
theorem limit_iff_terminal {D : Diagram J C} (c : ConeOver D) : Limit D c.leg ↔ Terminal c := by
  constructor
  · intro h d
    obtain ⟨x, hx, only⟩ := h.mediate d.vertex d.leg d.comm
    exact ⟨⟨x, hx⟩, fun y => Subtype.ext (only y.1 y.2)⟩
  · intro h
    refine ⟨c.comm, fun S a ha => ?_⟩
    obtain ⟨x, only⟩ := h ⟨S, a, ha⟩
    exact ⟨x.1, x.2, fun y hy => congrArg Subtype.val (only ⟨y, hy⟩)⟩

/-- cat.limits.cone-category.proof step 4. The inverse in `C` is a map of cones. -/
theorem inverseMap {D : Diagram J C} {c d : ConeOver D} {x : c.vertex ⟶ d.vertex}
    {y : d.vertex ⟶ c.vertex} (hx : IsMap c d x) (inv : Inverse x y) : IsMap d c y := by
  intro j
  calc
    y ≫ c.leg j = y ≫ (x ≫ d.leg j) := by rw [hx j]
    _ = (y ≫ x) ≫ d.leg j := (Category.assoc _ _ _).symm
    _ = d.leg j := by rw [inv.2, Category.id_comp]

/-- cat.limits.cone-category.proof, clauses 1 to 3. -/
theorem coneCategoryLaws (D : Diagram J C) :
    ((∀ c : ConeOver D, (𝟙 c : c ⟶ c).1 = 𝟙 c.vertex) ∧
      ∀ {c d e : ConeOver D} (x : c ⟶ d) (y : d ⟶ e), (x ≫ y).1 = x.1 ≫ y.1) ∧
    (∀ {L : C} (l : ∀ j, L ⟶ D.obj j),
      Limit D l ↔ ∃ h : Cone D l, Terminal (⟨L, l, h⟩ : ConeOver D)) ∧
    (∀ {c d : ConeOver D} (x : c ⟶ d), (IsIso x ↔ IsIso x.1) ∧
      ∀ y : d.vertex ⟶ c.vertex, Inverse x.1 y → ∃ h : IsMap d c y, Inverse x ⟨y, h⟩) := by
  have back {c d : ConeOver D} (x : c ⟶ d) (y : d.vertex ⟶ c.vertex) (inv : Inverse x.1 y) :
      ∃ h : IsMap d c y, Inverse x ⟨y, h⟩ :=
    ⟨inverseMap x.2 inv, Subtype.ext inv.1, Subtype.ext inv.2⟩
  refine ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, fun {L} l => ⟨fun h => ⟨h.cone, ?_⟩, ?_⟩,
    fun x => ⟨?_, back x⟩⟩
  · exact (limit_iff_terminal ⟨L, l, h.cone⟩).mp h
  · rintro ⟨h, terminal⟩
    exact (limit_iff_terminal ⟨L, l, h⟩).mpr terminal
  · rw [isIso_iff, isIso_iff]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y.1, congrArg Subtype.val hy.1, congrArg Subtype.val hy.2⟩
    · rintro ⟨y, inv⟩
      obtain ⟨h, inv'⟩ := back x y inv
      exact ⟨_, inv'⟩

/-! ### cat.limits.unique -/

/-- cat.limits.unique.proof step 1. A self-map that keeps the legs of a limit is the identity. -/
theorem selfMap {D : Diagram J C} {L : C} {l : ∀ j, L ⟶ D.obj j} (h : Limit D l) (r : L ⟶ L)
    (hr : ∀ j, r ≫ l j = l j) : r = 𝟙 L :=
  (h.mediate L l h.cone).unique hr fun j => Category.id_comp (l j)

/-- cat.limits.unique.proof. The inverse is the mediating arrow in the other direction. -/
theorem unique {D : Diagram J C} {L L' : C} {l : ∀ j, L ⟶ D.obj j} {l' : ∀ j, L' ⟶ D.obj j}
    (h : Limit D l) (h' : Limit D l') :
    ∃ (x : L' ⟶ L) (y : L ⟶ L'), (∀ j, x ≫ l j = l' j) ∧ (∀ j, y ≫ l' j = l j) ∧ Inverse x y ∧
      ∀ x' : L' ⟶ L, (∀ j, x' ≫ l j = l' j) → x' = x := by
  -- Step 2. One arrow each way.
  obtain ⟨x, hx, only⟩ := h.mediate L' l' h'.cone
  obtain ⟨y, hy, _⟩ := h'.mediate L l h.cone
  -- Step 3. The round trips.
  have first (j : J) : (y ≫ x) ≫ l j = l j := by rw [Category.assoc, hx, hy]
  have second (j : J) : (x ≫ y) ≫ l' j = l' j := by rw [Category.assoc, hy, hx]
  exact ⟨x, y, hx, hy, ⟨selfMap h' _ second, selfMap h _ first⟩, only⟩

/-- The same in one sentence: exactly one arrow commutes with the legs, and it is an isomorphism. -/
theorem uniqueArrow {D : Diagram J C} {L L' : C} {l : ∀ j, L ⟶ D.obj j} {l' : ∀ j, L' ⟶ D.obj j}
    (h : Limit D l) (h' : Limit D l') :
    ∃ x : L' ⟶ L, (∀ j, x ≫ l j = l' j) ∧ IsIso x ∧
      ∀ x' : L' ⟶ L, (∀ j, x' ≫ l j = l' j) → x' = x := by
  obtain ⟨x, y, hx, _, inv, only⟩ := unique h h'
  exact ⟨x, hx, (isIso_iff x).mpr ⟨y, inv⟩, only⟩

/-- cat.limits.unique.proof-terminal. -/
theorem uniqueTerminal {D : Diagram J C} {L L' : C} {l : ∀ j, L ⟶ D.obj j}
    {l' : ∀ j, L' ⟶ D.obj j} (h : Limit D l) (h' : Limit D l') :
    ∃ x : L' ⟶ L, (∀ j, x ≫ l j = l' j) ∧ IsIso x ∧
      ∀ x' : L' ⟶ L, (∀ j, x' ≫ l j = l' j) → x' = x := by
  -- Step 1. Both limits are terminal cones.
  obtain ⟨cone, terminal⟩ := ((coneCategoryLaws D).2.1 l).mp h
  obtain ⟨cone', terminal'⟩ := ((coneCategoryLaws D).2.1 l').mp h'
  -- Step 2. Terminal objects are unique.
  obtain ⟨i, only⟩ := (terminalIso terminal' terminal).2
  -- Step 3. Back to `C`.
  exact ⟨i.hom.1, i.hom.2, ((coneCategoryLaws D).2.2 i.hom).1.mp inferInstance,
    fun x' hx' => congrArg Subtype.val (only ⟨x', hx'⟩)⟩

/-! ### cat.limits.copy -/

/-- cat.limits.copy.proof step 1. The factor is the composite of `u` with the inverse of `o`. -/
theorem copyFactor {D : Diagram J C} {L L' : C} {l : ∀ j, L ⟶ D.obj j} {l' : ∀ j, L' ⟶ D.obj j}
    {o : L' ⟶ L} {o' : L ⟶ L'} (inv : Inverse o o') (fac : ∀ j, l' j = o ≫ l j) {V : C}
    {a : ∀ j, V ⟶ D.obj j} {x : V ⟶ L} (hx : ∀ j, x ≫ l j = a j)
    (only : ∀ y : V ⟶ L, (∀ j, y ≫ l j = a j) → y = x) (y : V ⟶ L') :
    (∀ j, y ≫ l' j = a j) ↔ y = x ≫ o' := by
  have same (j : J) : y ≫ l' j = (y ≫ o) ≫ l j := by rw [fac, Category.assoc]
  calc
    (∀ j, y ≫ l' j = a j) ↔ ∀ j, (y ≫ o) ≫ l j = a j := by simp only [same]
    _ ↔ y ≫ o = x := ⟨only _, fun e => by rw [e]; exact hx⟩
    _ ↔ y = x ≫ o' := by
      constructor
      · rintro rfl
        rw [Category.assoc, inv.1, Category.comp_id]
      · rintro rfl
        rw [Category.assoc, inv.2, Category.comp_id]

/-- cat.limits.copy.proof step 1. -/
theorem copyOfIso {D : Diagram J C} {L L' : C} {l : ∀ j, L ⟶ D.obj j} {l' : ∀ j, L' ⟶ D.obj j}
    (h : Limit D l) (h' : Cone D l') {o : L' ⟶ L} (fac : ∀ j, l' j = o ≫ l j) (iso : IsIso o) :
    Limit D l' := by
  obtain ⟨o', inv⟩ := (isIso_iff o).mp iso
  refine ⟨h', fun V a ha => ?_⟩
  obtain ⟨x, hx, only⟩ := h.mediate V a ha
  have test := copyFactor inv fac hx only
  exact ⟨x ≫ o', (test _).mpr rfl, fun y hy => (test y).mp hy⟩

/-- cat.limits.copy.proof. Both directions, and the list of all limits. -/
theorem copy {D : Diagram J C} {L : C} {l : ∀ j, L ⟶ D.obj j} (h : Limit D l) :
    (∀ {L' : C} (l' : ∀ j, L' ⟶ D.obj j) (o : L' ⟶ L), Cone D l' → (∀ j, l' j = o ≫ l j) →
      (Limit D l' ↔ IsIso o)) ∧
    ∀ {L' : C} (l' : ∀ j, L' ⟶ D.obj j),
      Limit D l' ↔ ∃ o : L' ⟶ L, IsIso o ∧ ∀ j, l' j = o ≫ l j := by
  -- Step 2. The factor is the one isomorphism of the uniqueness theorem.
  have isoOfCopy {L' : C} {l' : ∀ j, L' ⟶ D.obj j} {o : L' ⟶ L} (fac : ∀ j, l' j = o ≫ l j)
      (h' : Limit D l') : IsIso o := by
    obtain ⟨x, _, iso, only⟩ := uniqueArrow h h'
    have same : o = x := only o fun j => (fac j).symm
    rw [same]
    exact iso
  refine ⟨fun l' o cone fac => ⟨isoOfCopy fac, copyOfIso h cone fac⟩, fun l' => ⟨fun h' => ?_, ?_⟩⟩
  · -- Step 3. Every limit factors.
    obtain ⟨o, ho, _⟩ := h.mediate _ l' h'.cone
    exact ⟨o, isoOfCopy (fun j => (ho j).symm) h', fun j => (ho j).symm⟩
  · rintro ⟨o, iso, fac⟩
    have cone : Cone D l' := fun {i j} e => by
      rw [fac, fac, Category.assoc, h.cone e]
    exact copyOfIso h cone fac iso

/-! ### cat.limits.arrows-into -/

/-- cat.limits.arrows-into.proof step 1. Composites with the legs of a cone form a cone. -/
theorem compositeCone {D : Diagram J C} {L V : C} {l : ∀ j, L ⟶ D.obj j} (h : Cone D l)
    (x : V ⟶ L) : Cone D fun j => x ≫ l j := by
  intro i j e
  calc
    (x ≫ l i) ≫ D.map e = x ≫ (l i ≫ D.map e) := Category.assoc _ _ _
    _ = x ≫ l j := by rw [h e]

/-- The map from the arrows `V ⟶ L` to the cones with vertex `V`. -/
def toCone {D : Diagram J C} {L : C} {l : ∀ j, L ⟶ D.obj j} (h : Cone D l) (V : C) (x : V ⟶ L) :
    {a : ∀ j, V ⟶ D.obj j // Cone D a} :=
  ⟨fun j => x ≫ l j, compositeCone h x⟩

/-- cat.limits.arrows-into.proof, clauses 1 to 3 and the last sentence of the statement. -/
theorem arrowsInto {D : Diagram J C} {L : C} {l : ∀ j, L ⟶ D.obj j} (h : Cone D l) :
    (∀ {V : C} (x : V ⟶ L), Cone D fun j => x ≫ l j) ∧
    (Limit D l ↔ ∀ V : C, Function.Bijective (toCone h V)) ∧
    (Limit D l → ∃ back : ∀ V : C, {a : ∀ j, V ⟶ D.obj j // Cone D a} → (V ⟶ L),
      (∀ V a j, back V a ≫ l j = a.1 j) ∧
      ∀ V, Function.LeftInverse (back V) (toCone h V) ∧
        Function.RightInverse (back V) (toCone h V)) ∧
    (∀ {V W : C} (k : W ⟶ V) (x : V ⟶ L) (a : ∀ j, V ⟶ D.obj j), (∀ j, x ≫ l j = a j) →
      ∀ j, (k ≫ x) ≫ l j = k ≫ a j) ∧
    (Limit D l → ∀ {V : C} (x y : V ⟶ L), (∀ j, x ≫ l j = y ≫ l j) → x = y) := by
  have inverse (lim : Limit D l) :
      ∃ back : ∀ V : C, {a : ∀ j, V ⟶ D.obj j // Cone D a} → (V ⟶ L),
      (∀ V a j, back V a ≫ l j = a.1 j) ∧
      ∀ V, Function.LeftInverse (back V) (toCone h V) ∧
        Function.RightInverse (back V) (toCone h V) := by
    -- Step 3. The mediating arrow gives the inverse.
    choose back legs only using fun (V : C) (a : {a : ∀ j, V ⟶ D.obj j // Cone D a}) =>
      lim.mediate V a.1 a.2
    exact ⟨back, legs, fun V => ⟨fun x => (only V (toCone h V x) x fun _ => rfl).symm,
      fun a => Subtype.ext (funext (legs V a))⟩⟩
  refine ⟨compositeCone h, ⟨fun lim V => ?_, fun bij => ⟨h, fun V a ha => ?_⟩⟩, inverse, ?_, ?_⟩
  · -- Step 2. Every cone has exactly one mediating arrow.
    refine ⟨fun x y same => ?_, fun a => ?_⟩
    · exact (lim.mediate V _ (compositeCone h y)).unique
        (fun j => congrFun (congrArg Subtype.val same) j) fun _ => rfl
    · obtain ⟨x, hx, _⟩ := lim.mediate V a.1 a.2
      exact ⟨x, Subtype.ext (funext hx)⟩
  · obtain ⟨x, hx⟩ := (bij V).2 ⟨a, ha⟩
    have legs (j : J) : x ≫ l j = a j := congrFun (congrArg Subtype.val hx) j
    exact ⟨x, legs, fun y hy => (bij V).1 (Subtype.ext (funext fun j => (hy j).trans (legs j).symm))⟩
  · -- Step 4. Change of vertex.
    intro V W k x a hx j
    rw [Category.assoc, hx]
  · intro lim V x y same
    obtain ⟨back, _, both⟩ := inverse lim
    exact (both V).1.injective (Subtype.ext (funext same))

/-- x.cat.limits.copies-and-arrows.solution, parts (a), (b) and the two remarks of (c). -/
theorem copiesAndArrows {D : Diagram J C} {L : C} {l : ∀ j, L ⟶ D.obj j} (h : Limit D l) :
    (∀ {L' : C} (l' : ∀ j, L' ⟶ D.obj j) (o : L' ⟶ L), Cone D l' → (∀ j, l' j = o ≫ l j) →
      IsIso o → Limit D l') ∧
    (∀ V : C, ∃ back : {a : ∀ j, V ⟶ D.obj j // Cone D a} → (V ⟶ L),
      (∀ a j, back a ≫ l j = a.1 j) ∧ (∀ x, back (toCone h.cone V x) = x) ∧
      ∀ a, toCone h.cone V (back a) = a) ∧
    (∀ {M : C} (m : ∀ j, M ⟶ D.obj j),
      ((∀ {V : C} (x : V ⟶ M), Cone D fun j => x ≫ m j) ↔ Cone D m)) := by
  refine ⟨fun {L'} l' o cone fac iso => ⟨cone, fun V a ha => ?_⟩, fun V => ?_, fun {M} m => ?_⟩
  · obtain ⟨o', inv⟩ := (isIso_iff o).mp iso
    obtain ⟨x, hx, only⟩ := h.mediate V a ha
    refine ⟨x ≫ o', fun j => ?_, fun y hy => ?_⟩
    · -- There is an arrow to `L'`.
      calc
        (x ≫ o') ≫ l' j = x ≫ (o' ≫ o) ≫ l j := by rw [fac]; simp only [Category.assoc]
        _ = x ≫ l j := by rw [inv.2, Category.id_comp]
        _ = a j := hx j
    · -- There is only one.
      have same : y ≫ o = x := only _ fun j => by rw [Category.assoc, ← fac]; exact hy j
      rw [← same, Category.assoc, inv.1, Category.comp_id]
  · obtain ⟨back, legs, both⟩ := (arrowsInto h.cone).2.2.1 h
    exact ⟨back V, legs V, (both V).1, (both V).2⟩
  · refine ⟨fun all i j e => ?_, fun hm => compositeCone hm⟩
    have test := all (𝟙 M) e
    simpa only [Category.id_comp] using test

/-! ### cat.limits.dual -/

/-- cat.limits.diagram, reversal. -/
def reverse (D : Diagram J C) : Diagram Jᵒᵖ Cᵒᵖ where
  obj j := op (D.obj j.unop)
  map e := (D.map e.unop).op

/-- The legs of a cocone under `D`, read in the opposite category. -/
def star {D : Diagram J C} {V : C} (a : ∀ j, D.obj j ⟶ V) : ∀ j, op V ⟶ (reverse D).obj j :=
  fun j => (a j.unop).op

/-- The legs of a cone over the reversed diagram, read in `C`. -/
def unstar {D : Diagram J C} {V : Cᵒᵖ} (a : ∀ j, V ⟶ (reverse D).obj j) : ∀ j, D.obj j ⟶ V.unop :=
  fun j => (a (op j)).unop

/-- cat.limits.dual.proof-by-duality step 1. The two equations for one edge are the same. -/
theorem cocone_iff {D : Diagram J C} {V : C} (a : ∀ j, D.obj j ⟶ V) :
    Cocone D a ↔ Cone (reverse D) (star a) := by
  constructor
  · intro h i j e
    exact congrArg Quiver.Hom.op (h e.unop)
  · intro h i j e
    exact congrArg Quiver.Hom.unop (h e.op)

/-- cat.limits.dual.proof-by-duality step 2. -/
theorem map_iff {D : Diagram J C} {V W : C} (a : ∀ j, D.obj j ⟶ V) (b : ∀ j, D.obj j ⟶ W)
    (x : V ⟶ W) : (∀ j, a j ≫ x = b j) ↔ ∀ j, x.op ≫ star a j = star b j :=
  ⟨fun h j => congrArg Quiver.Hom.op (h j.unop), fun h j => congrArg Quiver.Hom.unop (h (op j))⟩

/-- cat.limits.dual, clause 1. -/
theorem colimit_iff {D : Diagram J C} {L : C} (l : ∀ j, D.obj j ⟶ L) :
    Colimit D l ↔ Limit (reverse D) (star l) := by
  constructor
  · intro h
    refine ⟨(cocone_iff l).mp h.cocone, fun S a ha => ?_⟩
    obtain ⟨x, hx, only⟩ := h.mediate S.unop (unstar a) ((cocone_iff (unstar a)).mpr ha)
    exact ⟨x.op, (map_iff l (unstar a) x).mp hx, fun y hy =>
      congrArg Quiver.Hom.op (only y.unop ((map_iff l (unstar a) y.unop).mpr hy))⟩
  · intro h
    refine ⟨(cocone_iff l).mpr h.cone, fun S a ha => ?_⟩
    obtain ⟨x, hx, only⟩ := h.mediate (op S) (star a) ((cocone_iff a).mp ha)
    exact ⟨x.unop, (map_iff l a x.unop).mpr hx, fun y hy =>
      congrArg Quiver.Hom.unop (only y.op ((map_iff l a y).mp hy))⟩

/-- cat.limits.colimit. A cocone under `D`. -/
structure CoconeUnder (D : Diagram J C) where
  vertex : C
  leg : ∀ j, D.obj j ⟶ vertex
  comm : Cocone D leg

/-- x.cat.limits.cocones.solution (a). The category of cocones, with the identities and composites
of `C`. -/
instance coconeCategory (D : Diagram J C) : Category (CoconeUnder D) where
  Hom c d := {x : c.vertex ⟶ d.vertex // ∀ j, c.leg j ≫ x = d.leg j}
  id c := ⟨𝟙 c.vertex, fun j => Category.comp_id (c.leg j)⟩
  comp {c d e} x y := ⟨x.1 ≫ y.1, fun j => by
    calc
      c.leg j ≫ x.1 ≫ y.1 = (c.leg j ≫ x.1) ≫ y.1 := (Category.assoc _ _ _).symm
      _ = d.leg j ≫ y.1 := by rw [x.2 j]
      _ = e.leg j := y.2 j⟩
  id_comp x := Subtype.ext (Category.id_comp x.1)
  comp_id x := Subtype.ext (Category.comp_id x.1)
  assoc x y z := Subtype.ext (Category.assoc x.1 y.1 z.1)

/-- cat.limits.dual.proof-by-duality step 3. From cocones to the opposite of the category of cones
over the reversed diagram. -/
def toOpposite (D : Diagram J C) : CoconeUnder D ⥤ (ConeOver (reverse D))ᵒᵖ where
  obj c := op ⟨op c.vertex, star c.leg, (cocone_iff c.leg).mp c.comm⟩
  map {c d} x := Quiver.Hom.op ⟨x.1.op, (map_iff c.leg d.leg x.1).mp x.2⟩

/-- The way back. -/
def fromOpposite (D : Diagram J C) : (ConeOver (reverse D))ᵒᵖ ⥤ CoconeUnder D where
  obj c := ⟨c.unop.vertex.unop, unstar c.unop.leg, (cocone_iff (unstar c.unop.leg)).mpr c.unop.comm⟩
  map {c d} x := ⟨x.unop.1.unop,
    (map_iff (unstar c.unop.leg) (unstar d.unop.leg) x.unop.1.unop).mpr x.unop.2⟩

/-- The map from the arrows `L ⟶ V` to the cocones with vertex `V`. -/
def toCocone {D : Diagram J C} {L : C} {l : ∀ j, D.obj j ⟶ L} (h : Cocone D l) (V : C)
    (x : L ⟶ V) : {a : ∀ j, D.obj j ⟶ V // Cocone D a} :=
  ⟨fun j => l j ≫ x, by
    have star : Cone (reverse D) (star fun j => l j ≫ x) :=
      compositeCone (V := op V) (l := star l) ((cocone_iff l).mp h) x.op
    rw [cocone_iff]
    exact star⟩

/-- cat.limits.dual.proof-by-duality, clauses 1 to 5. -/
theorem dual (D : Diagram J C) :
    (∀ {V : C} (a : ∀ j, D.obj j ⟶ V), (Cocone D a ↔ Cone (reverse D) (star a)) ∧
      (Colimit D a ↔ Limit (reverse D) (star a))) ∧
    (toOpposite D ⋙ fromOpposite D = 𝟭 _ ∧ fromOpposite D ⋙ toOpposite D = 𝟭 _ ∧
      ∀ c : CoconeUnder D, Colimit D c.leg ↔ Initial c) ∧
    (∀ {L L' : C} {l : ∀ j, D.obj j ⟶ L} {l' : ∀ j, D.obj j ⟶ L'}, Colimit D l → Colimit D l' →
      ∃ x : L ⟶ L', (∀ j, l j ≫ x = l' j) ∧ IsIso x ∧
        ∀ x' : L ⟶ L', (∀ j, l j ≫ x' = l' j) → x' = x) ∧
    (∀ {L L' : C} {l : ∀ j, D.obj j ⟶ L} {l' : ∀ j, D.obj j ⟶ L'} (o : L ⟶ L'), Colimit D l →
      Cocone D l' → (∀ j, l j ≫ o = l' j) → (Colimit D l' ↔ IsIso o)) ∧
    (∀ {L : C} {l : ∀ j, D.obj j ⟶ L} (h : Cocone D l),
      Colimit D l ↔ ∀ V : C, Function.Bijective (toCocone h V)) := by
  refine ⟨fun a => ⟨cocone_iff a, colimit_iff a⟩, ⟨rfl, rfl, fun c => ?_⟩, ?_, ?_, ?_⟩
  · -- Step 3. Colimit, limit of the reversed diagram, terminal cone, initial cocone.
    rw [colimit_iff, limit_iff_terminal ⟨op c.vertex, star c.leg, (cocone_iff c.leg).mp c.comm⟩,
      (FormalDuality.endNotions _).2]
    constructor
    · intro h d
      obtain ⟨x, only⟩ := h ((toOpposite D).obj d)
      exact ⟨(fromOpposite D).map x, fun y => congrArg (fromOpposite D).map
        (only ((toOpposite D).map y))⟩
    · intro h d
      obtain ⟨x, only⟩ := h ((fromOpposite D).obj d)
      exact ⟨(toOpposite D).map x, fun y => congrArg (toOpposite D).map
        (only ((fromOpposite D).map y))⟩
  · -- Step 4. Uniqueness, read in the opposite category.
    intro L L' l l' h h'
    obtain ⟨x, hx, iso, only⟩ := uniqueArrow ((colimit_iff l).mp h) ((colimit_iff l').mp h')
    exact ⟨x.unop, (map_iff l l' x.unop).mpr hx, (FormalDuality.isoNotions x.unop).2.mpr iso,
      fun x' hx' => congrArg Quiver.Hom.unop (only x'.op ((map_iff l l' x').mp hx'))⟩
  · -- Step 4. Copies.
    intro L L' l l' o h h' fac
    rw [colimit_iff, (FormalDuality.isoNotions o).2]
    exact (copy ((colimit_iff l).mp h)).1 (star l') o.op ((cocone_iff l').mp h')
      fun j => ((map_iff l l' o).mp fac j).symm
  · -- Step 4. Arrows out of the colimit.
    intro L l h
    have cone : Cone (reverse D) (star l) := (cocone_iff l).mp h
    rw [colimit_iff, (arrowsInto cone).2.1]
    constructor
    · intro bij V
      refine ⟨fun x y same => ?_, fun a => ?_⟩
      · apply Quiver.Hom.op_inj
        apply (bij (op V)).1
        exact Subtype.ext (funext fun j => congrArg Quiver.Hom.op
          (congrFun (congrArg Subtype.val same) j.unop))
      · obtain ⟨x, hx⟩ := (bij (op V)).2 ⟨star a.1, (cocone_iff a.1).mp a.2⟩
        exact ⟨x.unop, Subtype.ext (funext fun j => congrArg Quiver.Hom.unop
          (congrFun (congrArg Subtype.val hx) (op j)))⟩
    · intro bij V
      refine ⟨fun x y same => ?_, fun a => ?_⟩
      · apply Quiver.Hom.unop_inj
        apply (bij V.unop).1
        exact Subtype.ext (funext fun j => congrArg Quiver.Hom.unop
          (congrFun (congrArg Subtype.val same) (op j)))
      · obtain ⟨x, hx⟩ := (bij V.unop).2 ⟨unstar a.1, (cocone_iff (unstar a.1)).mpr a.2⟩
        exact ⟨x.op, Subtype.ext (funext fun j => congrArg Quiver.Hom.op
          (congrFun (congrArg Subtype.val hx) j.unop))⟩

/-- x.cat.limits.cocones.solution, parts (a) to (c), without duality. -/
theorem cocones (D : Diagram J C) :
    ((∀ c : CoconeUnder D, (𝟙 c : c ⟶ c).1 = 𝟙 c.vertex) ∧
      ∀ {c d e : CoconeUnder D} (x : c ⟶ d) (y : d ⟶ e), (x ≫ y).1 = x.1 ≫ y.1) ∧
    (∀ c : CoconeUnder D, Colimit D c.leg ↔ Initial c) ∧
    (∀ c d : CoconeUnder D, Colimit D c.leg → Colimit D d.leg →
      (∃! _i : c ≅ d, True) ∧ ∃ x : c.vertex ⟶ d.vertex, (∀ j, c.leg j ≫ x = d.leg j) ∧ IsIso x ∧
        ∀ x' : c.vertex ⟶ d.vertex, (∀ j, c.leg j ≫ x' = d.leg j) → x' = x) := by
  have initial (c : CoconeUnder D) : Colimit D c.leg ↔ Initial c := by
    constructor
    · intro h d
      obtain ⟨x, hx, only⟩ := h.mediate d.vertex d.leg d.comm
      exact ⟨⟨x, hx⟩, fun y => Subtype.ext (only y.1 y.2)⟩
    · intro h
      refine ⟨c.comm, fun S a ha => ?_⟩
      obtain ⟨x, only⟩ := h ⟨S, a, ha⟩
      exact ⟨x.1, x.2, fun y hy => congrArg Subtype.val (only ⟨y, hy⟩)⟩
  refine ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, initial, fun c d hc hd => ?_⟩
  have old {c : CoconeUnder D} (h : Colimit D c.leg) : SetQuotients.Initial c := fun d => by
    obtain ⟨x, only⟩ := (initial c).mp h d
    exact ⟨x, trivial, fun y _ => only y⟩
  obtain ⟨i, _, only⟩ := SetQuotients.initialIso (old hc) (old hd)
  refine ⟨⟨i, trivial, only⟩, i.hom.1, i.hom.2, ?_, fun x' hx' => ?_⟩
  · -- An inverse among cocones is an inverse in `C`.
    exact (isIso_iff _).mpr ⟨i.inv.1, congrArg Subtype.val i.hom_inv_id,
      congrArg Subtype.val i.inv_hom_id⟩
  · exact congrArg Subtype.val
      (TerminalObjects.sameFrom ((initial c).mp hc) (⟨x', hx'⟩ : c ⟶ d) i.hom)

end

end Arche.Lessons.Category.LimitCones

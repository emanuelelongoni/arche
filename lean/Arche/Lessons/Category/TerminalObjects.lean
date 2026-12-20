import Arche.Lessons.Category.Cancellation
import Arche.Lessons.Category.FormalDuality
import Arche.Lessons.Category.SeparatingTerminal
import Arche.Lessons.Category.Universal
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Data.ZMod.Basic

/-!
Certificates for initial, terminal and null objects (issue 491). In Lean, `f ≫ g` is the prose
`g ∘ f`. The notions are `Universal.Initial`, `Universal.Terminal` and `Universal.Null`. Mathlib's
`IsInitial`, `IsTerminal` and zero objects are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.TerminalObjects

open CategoryTheory Arche.Lessons.Category.Universal IsomorphismRules

universe v u w t s

section General

variable {C : Type u} [Category.{v} C]

/-- cat.cancel.initial. Two arrows out of an initial object with the same target are equal. -/
theorem sameFrom {I X : C} (h : Initial I) (f g : I ⟶ X) : f = g := by
  obtain ⟨k, only⟩ := h X
  exact (only f).trans (only g).symm

/-- cat.cancel.initial. Two arrows into a terminal object with the same source are equal. -/
theorem sameInto {T X : C} (h : Terminal T) (f g : X ⟶ T) : f = g := by
  obtain ⟨k, only⟩ := h X
  exact (only f).trans (only g).symm

/-- cat.terminal.null. Exactly one arrow each way for every object. -/
theorem null_iff (Z : C) :
    Null Z ↔ ∀ X : C, (∃! _f : Z ⟶ X, True) ∧ ∃! _f : X ⟶ Z, True := by
  constructor
  · rintro ⟨i, t⟩ X
    obtain ⟨f, hf⟩ := i X
    obtain ⟨g, hg⟩ := t X
    exact ⟨⟨f, trivial, fun k _ => hf k⟩, g, trivial, fun k _ => hg k⟩
  · intro h
    refine ⟨fun X => ?_, fun X => ?_⟩
    · obtain ⟨f, _, hf⟩ := (h X).1
      exact ⟨f, fun k => hf k trivial⟩
    · obtain ⟨f, _, hf⟩ := (h X).2
      exact ⟨f, fun k => hf k trivial⟩

/-- cat.terminal.closed-under-iso.proof, steps 1 and 2. -/
theorem initialCopy {I J : C} (i : I ≅ J) (h : Initial I) :
    Initial J ∧ ∀ (X : C) (f : I ⟶ X) (g : J ⟶ X), g = i.inv ≫ f := by
  -- Step 2. Every arrow out of J is the one that was found.
  have unique (X : C) (f : I ⟶ X) (g : J ⟶ X) : g = i.inv ≫ f := by
    have same : i.hom ≫ g = f := sameFrom h _ _
    calc
      g = (i.inv ≫ i.hom) ≫ g := by rw [i.inv_hom_id, Category.id_comp]
      _ = i.inv ≫ (i.hom ≫ g) := Category.assoc _ _ _
      _ = i.inv ≫ f := by rw [same]
  refine ⟨fun X => ?_, unique⟩
  -- Step 1. An arrow exists.
  obtain ⟨f, _⟩ := h X
  exact ⟨i.inv ≫ f, fun g => unique X f g⟩

/-- cat.terminal.closed-under-iso.proof, all steps, with the last sentence of the statement. -/
theorem closedUnderIso {I J : C} (i : I ≅ J) :
    (Initial I → Initial J ∧ ∀ (X : C) (f : I ⟶ X) (g : J ⟶ X), g = i.inv ≫ f) ∧
    (Terminal I → Terminal J ∧ ∀ (X : C) (f : X ⟶ I) (g : X ⟶ J), g = f ≫ i.hom) ∧
    (Initial I → ∀ J' : C, Initial J' ↔ Nonempty (I ≅ J')) := by
  refine ⟨initialCopy i, fun h => ?_, fun h J' => ⟨fun h' => ?_, fun ⟨j⟩ => (initialCopy j h).1⟩⟩
  · -- Step 3. Read steps 1 and 2 in the opposite category.
    have start : Initial (Opposite.op I) := (FormalDuality.endNotions I).2.mp h
    have iso : Opposite.op I ≅ Opposite.op J := i.symm.op
    obtain ⟨copy, formula⟩ := initialCopy i.symm.op start
    exact ⟨(FormalDuality.endNotions J).2.mpr copy,
      fun X f g => Quiver.Hom.op_inj (formula (.op X) f.op g.op)⟩
  · obtain ⟨f, _⟩ := h J'
    obtain ⟨g, _⟩ := h' I
    exact ⟨⟨f, g, sameFrom h _ _, sameFrom h' _ _⟩⟩

/-- cat.terminal.monic.proof, steps 2 and 3, for any source `A`. -/
theorem monicIntoTerminal {T A : C} (h : Terminal T) (e : A ⟶ T) :
    Mono e ↔ ∀ (Y : C) (g k : Y ⟶ A), g = k := by
  constructor
  · -- Step 3. Every pair passes the test.
    intro mono Y g k
    have test : g ≫ e = k ≫ e := sameInto h _ _
    exact mono.right_cancellation g k test
  · -- Step 2. The condition is enough.
    intro atMostOne
    exact ⟨fun g k _ => atMostOne _ g k⟩

/-- cat.terminal.monic.proof, with the remark on any object and the case of a null object. -/
theorem monic {T : C} (h : Terminal T) :
    (∀ {X : C} (f : T ⟶ X), Mono f) ∧
    (∀ {Z : C} (_ : Initial Z) (e : Z ⟶ T), Mono e ↔ ∀ (Y : C) (g k : Y ⟶ Z), g = k) ∧
    (∀ {A : C} (e : A ⟶ T), Mono e ↔ ∀ (Y : C) (g k : Y ⟶ A), g = k) ∧
    (∀ {Z : C} (_ : Null Z) (e : Z ⟶ T), Mono e) := by
  refine ⟨fun f => ⟨fun g k _ => ?_⟩, fun _ e => monicIntoTerminal h e, monicIntoTerminal h,
    fun null e => (monicIntoTerminal h e).mpr fun _ g k => sameInto null.2 g k⟩
  -- Step 1. There is only one arrow into 1.
  exact sameInto h g k

/-- cat.terminal.initial-separator.proof, both clauses. -/
theorem initialSeparator {I : C} (h : Initial I) :
    (SeparatingTerminal.Separator I → ∀ {X Y : C} (f g : X ⟶ Y), f = g) ∧
    ((∀ ⦃X Y : C⦄ (f g : X ⟶ Y), f = g) → ∀ S : C, SeparatingTerminal.Separator S) := by
  constructor
  · intro separates X Y f g
    by_contra different
    obtain ⟨s, shown⟩ := separates f g different
    have same : s ≫ f = s ≫ g := sameFrom h _ _
    exact shown same
  · intro thin S X Y f g different
    exact (different (thin f g)).elim

end General

/-! ### How many ends -/

/-- cat.terminal.any-number.proof, step 1. Copies of `A`, the integers and `B`. -/
inductive Ends (A : Type u) (B : Type v) : Type (max u v)
  | low (a : A)
  | mid (n : ℤ)
  | high (b : B)

namespace Ends

variable {A : Type u} {B : Type v}

/-- The three rules. -/
inductive Below : Ends A B → Ends A B → Prop
  | start (a : A) (y : Ends A B) : Below (low a) y
  | finish (x : Ends A B) (b : B) : Below x (high b)
  | between {m n : ℤ} (le : m ≤ n) : Below (mid m) (mid n)

/-- Step 2. Reflexive: one rule for each kind of element. -/
theorem Below.refl : ∀ x : Ends A B, Below x x
  | low a => .start a _
  | mid _ => .between le_rfl
  | high b => .finish _ b

/-- Step 2. Transitive. If neither end decides, all three elements are integers. -/
theorem Below.trans {x y z : Ends A B} (h : Below x y) (k : Below y z) : Below x z := by
  cases h with
  | start a => exact .start a z
  | finish _ b => cases k with
    | finish _ c => exact .finish x c
  | between le => cases k with
    | finish _ c => exact .finish _ c
    | between le' => exact .between (le.trans le')

instance : Preorder (Ends A B) where
  le := Below
  le_refl := Below.refl
  le_trans _ _ _ := Below.trans

end Ends

/-- In a preorder category, initial means below everything. -/
theorem initial_iff {P : Type u} [Preorder P] (x : P) : Initial x ↔ ∀ y, x ≤ y :=
  ⟨fun h y => leOfHom (h y).choose,
    fun h y => ⟨homOfLE (h y), fun _ => Subsingleton.elim _ _⟩⟩

/-- In a preorder category, terminal means above everything. -/
theorem terminal_iff {P : Type u} [Preorder P] (y : P) : Terminal y ↔ ∀ x, x ≤ y :=
  ⟨fun h x => leOfHom (h x).choose,
    fun h x => ⟨homOfLE (h x), fun _ => Subsingleton.elim _ _⟩⟩

/-- cat.terminal.any-number.proof. `low` and `high` are the copies of `A` and `B`. -/
theorem anyNumber (A : Type u) (B : Type v) :
    ∃ (P : Type (max u v)) (_ : Preorder P) (a : A → P) (b : B → P),
      Function.Injective a ∧ Function.Injective b ∧
      (∀ x : P, Initial x ↔ ∃ i, a i = x) ∧ (∀ y : P, Terminal y ↔ ∃ j, b j = y) := by
  refine ⟨Ends A B, inferInstance, Ends.low, Ends.high, fun _ _ h => Ends.low.inj h,
    fun _ _ h => Ends.high.inj h, fun x => ?_, fun y => ?_⟩
  · -- Step 3. The initial objects.
    rw [initial_iff]
    constructor
    · intro h
      cases x with
      | low a => exact ⟨a, rfl⟩
      | mid n =>
        cases (h (.mid (n - 1)) : Ends.Below _ _) with
        | between le => omega
      | high b => cases (h (.mid 0) : Ends.Below _ _)
    · rintro ⟨a, rfl⟩ y
      exact .start a y
  · -- Step 4. The terminal objects.
    rw [terminal_iff]
    constructor
    · intro h
      cases y with
      | low a => cases (h (.mid 0) : Ends.Below _ _)
      | mid n =>
        cases (h (.mid (n + 1)) : Ends.Below _ _) with
        | between le => omega
      | high b => exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩ x
      exact .finish x b

/-- cat.terminal.any-number, the familiar orders. -/
theorem familiarOrders :
    (∀ n : ℕ, Initial n ↔ n = 0) ∧ (∀ n : ℕ, ¬ Terminal n) ∧
    (∀ n : ℤ, ¬ Initial n) ∧ ∀ n : ℤ, ¬ Terminal n := by
  simp only [initial_iff, terminal_iff]
  refine ⟨fun n => ⟨fun h => Nat.le_zero.mp (h 0), fun h y => h ▸ Nat.zero_le y⟩,
    fun n h => ?_, fun n h => ?_, fun n h => ?_⟩
  · have := h (n + 1)
    omega
  · have := h (n - 1)
    omega
  · have := h (n + 1)
    omega

/-! ### Sets and pointed sets -/

/-- cat.cancel.empty, in the present vocabulary. -/
theorem initialSet (Z : Type u) : Initial Z ↔ IsEmpty Z := by
  rw [← Cancellation.initialSet]
  exact forall_congr' fun X => ⟨fun ⟨f, h⟩ => ⟨f, trivial, fun g _ => h g⟩,
    fun ⟨f, _, h⟩ => ⟨f, fun g => h g trivial⟩⟩

/-- cat.cancel.singleton, in the present vocabulary. -/
theorem terminalSet (T : Type u) : Terminal T ↔ ∃! _t : T, True := by
  rw [← Cancellation.terminalSet]
  exact forall_congr' fun X => ⟨fun ⟨f, h⟩ => ⟨f, trivial, fun g _ => h g⟩,
    fun ⟨f, _, h⟩ => ⟨f, fun g => h g trivial⟩⟩

/-- cat.terminal.monic, the example in sets. -/
theorem monicInSets {Z T : Type u} (hZ : Initial Z) (hT : Terminal T) (e : Z ⟶ T) : Mono e := by
  have none := (initialSet Z).mp hZ
  refine (monicIntoTerminal hT e).mpr fun Y g k => ?_
  apply ConcreteCategory.hom_ext
  exact fun y => (none.false (g y)).elim

/-- cat.terminal.null, the example. A pointed set with one element is a null object. -/
theorem pointedNull (O : Pointed.{u}) (one : ∀ x : O, x = O.point) : Null O := by
  constructor
  · -- The only element goes to the base point.
    intro B
    refine ⟨⟨fun _ => B.point, rfl⟩, fun g => Pointed.Hom.ext (funext fun x => ?_)⟩
    rw [one x]
    exact g.map_point
  · -- Only one value is possible.
    intro B
    exact ⟨⟨fun _ => O.point, rfl⟩, fun g => Pointed.Hom.ext (funext fun x => one _)⟩

/-- cat.terminal.null, the example and the non-example. -/
theorem nullExamples :
    (∀ O : Pointed.{u}, (∀ x : O, x = O.point) → Null O) ∧ ¬ ∃ Z : Type u, Null Z := by
  refine ⟨pointedNull, ?_⟩
  rintro ⟨Z, hi, ht⟩
  obtain ⟨z, _⟩ := (terminalSet Z).mp ht
  exact ((initialSet Z).mp hi).false z

/-! ### Groups with one element -/

/-- cat.terminal.trivial-group.proof, steps 1 and 2. Groups in any universes. -/
theorem oneElement {E : Type u} [Group E] (one : ∀ x : E, x = 1) (G : Type v) [Group G] :
    (∃ f : E →* G, ∀ g : E →* G, g = f) ∧ ∃ f : G →* E, ∀ g : G →* E, g = f := by
  constructor
  · -- Step 1. The identity goes to the identity.
    refine ⟨⟨⟨fun _ => 1, rfl⟩, fun _ _ => (one_mul 1).symm⟩, fun g => MonoidHom.ext fun x => ?_⟩
    rw [one x]
    exact g.map_one
  · -- Step 2. Only one value is possible, and both sides of the equation lie in E.
    exact ⟨⟨⟨fun _ => 1, rfl⟩, fun _ _ => (one _).symm⟩, fun g => MonoidHom.ext fun x => one _⟩

section Groups

variable {K : Type w} [Category.{t} K] (F : K ⥤ GrpCat.{u})

/-- In a category of groups with all homomorphisms, the arrows are the homomorphisms. -/
theorem lift_arrow [F.Full] {X Y : K} (f : F.obj X →* F.obj Y) :
    ∃ k : X ⟶ Y, (F.map k).hom = f := by
  obtain ⟨k, hk⟩ := F.map_surjective (GrpCat.ofHom f)
  exact ⟨k, by rw [hk]; rfl⟩

theorem same_arrow [F.Faithful] {X Y : K} {f g : X ⟶ Y} (h : (F.map f).hom = (F.map g).hom) :
    f = g := F.map_injective (GrpCat.hom_ext h)

/-- cat.terminal.trivial-group.proof, step 3. -/
theorem oneElement_null [F.Full] [F.Faithful] {T : K} (one : ∀ x : F.obj T, x = 1) : Null T := by
  constructor
  · intro X
    obtain ⟨f, only⟩ := (oneElement one (F.obj X)).1
    obtain ⟨k, _⟩ := lift_arrow F f
    exact ⟨k, fun g => same_arrow F ((only _).trans (only _).symm)⟩
  · intro X
    obtain ⟨f, only⟩ := (oneElement one (F.obj X)).2
    obtain ⟨k, _⟩ := lift_arrow F f
    exact ⟨k, fun g => same_arrow F ((only _).trans (only _).symm)⟩

/-- cat.terminal.trivial-group.proof, step 4. Compare the identity and the trivial homomorphism. -/
theorem oneElement_of [F.Full] {T : K} (h : ∀ f g : T ⟶ T, f = g) (x : F.obj T) : x = 1 := by
  obtain ⟨i, hi⟩ := lift_arrow F (MonoidHom.id (F.obj T))
  obtain ⟨t, ht⟩ := lift_arrow F (1 : F.obj T →* F.obj T)
  have equal : MonoidHom.id (F.obj T) = 1 := by rw [← hi, ← ht, h i t]
  exact DFunLike.congr_fun equal x

/-- cat.terminal.trivial-group.proof. `K` with a full and faithful functor to `GrpCat` is a category
whose objects are some groups and whose arrows are all homomorphisms between them. -/
theorem trivialGroup :
    (∀ {E : Type u} [Group E], (∀ x : E, x = 1) → ∀ (G : Type v) [Group G],
      (∃ f : E →* G, ∀ g : E →* G, g = f) ∧ ∃ f : G →* E, ∀ g : G →* E, g = f) ∧
    (∀ {K : Type w} [Category.{t} K] (F : K ⥤ GrpCat.{u}) [F.Full] [F.Faithful] (T : K),
      ((∀ x : F.obj T, x = 1) ↔ Initial T) ∧ ((∀ x : F.obj T, x = 1) ↔ Terminal T) ∧
      ((∀ x : F.obj T, x = 1) ↔ Null T)) := by
  refine ⟨fun one G _ => oneElement one G, fun F _ _ T => ⟨⟨fun h => (oneElement_null F h).1,
    fun h => oneElement_of F (sameFrom h)⟩, ⟨fun h => (oneElement_null F h).2,
    fun h => oneElement_of F (sameInto h)⟩, oneElement_null F,
    fun h => oneElement_of F (sameFrom h.1)⟩⟩

end Groups

/-- cat.terminal.trivial-group. The category of all groups, and that of all finite groups. -/
theorem trivialGroupExamples :
    (∀ T : GrpCat.{u}, ((∀ x : T, x = 1) ↔ Initial T) ∧ ((∀ x : T, x = 1) ↔ Terminal T) ∧
      ((∀ x : T, x = 1) ↔ Null T)) ∧
    (∀ T : ObjectProperty.FullSubcategory (fun G : GrpCat.{u} => Finite G),
      ((∀ x : T.obj, x = 1) ↔ Initial T) ∧ ((∀ x : T.obj, x = 1) ↔ Terminal T) ∧
      ((∀ x : T.obj, x = 1) ↔ Null T)) :=
  ⟨trivialGroup.{0}.2 (𝟭 GrpCat.{u}),
    trivialGroup.{0}.2 (ObjectProperty.ι (fun G : GrpCat.{u} => Finite G))⟩

/-- cat.terminal.trivial-group.proof, the last remark. One group, with its identity as only arrow. -/
theorem identityOnly (G : GrpCat.{u}) :
    Null (Discrete.mk (⟨G, rfl⟩ : {H : GrpCat.{u} // H = G})) := by
  constructor <;> rintro ⟨⟨_, rfl⟩⟩ <;> exact ⟨𝟙 _, fun _ => Subsingleton.elim _ _⟩

/-! ### Arrows into an initial object -/

/-- The two-element preorder in which each element precedes the other. -/
inductive Twins
  | a
  | b

instance : Preorder Twins where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

/-- cat.terminal.arrows-to-initial.proof, the paragraph on preorders. -/
theorem arrowsToMinimum {P : Type u} [Preorder P] {a : P} (min : ∀ x, a ≤ x) :
    Initial a ∧ ∀ x : P, (∀ f g : x ⟶ a, f = g) ∧ (Nonempty (x ⟶ a) ↔ Nonempty (x ≅ a)) := by
  have initial : Initial a := fun x => ⟨homOfLE (min x), fun _ => Subsingleton.elim _ _⟩
  refine ⟨initial, fun x => ⟨fun _ _ => Subsingleton.elim _ _, ?_, fun ⟨i⟩ => ⟨i.hom⟩⟩⟩
  rintro ⟨f⟩
  -- Both composites are parallel to identity arrows.
  let g : a ⟶ x := homOfLE (min x)
  have there : f ≫ g = 𝟙 x := Subsingleton.elim _ _
  have back : g ≫ f = 𝟙 a := Subsingleton.elim _ _
  exact ⟨⟨f, g, there, back⟩⟩

/-- cat.terminal.arrows-to-initial.proof. -/
theorem arrowsToInitial :
    -- Sets.
    (∀ Z : Type u, (Initial Z ↔ IsEmpty Z) ∧ (Initial Z → ∀ X : Type u, (X ⟶ Z) → IsEmpty X)) ∧
    -- Preorders.
    (∀ {P : Type u} [Preorder P] {a : P}, (∀ x, a ≤ x) → Initial a ∧
      ∀ x : P, (∀ f g : x ⟶ a, f = g) ∧ (Nonempty (x ⟶ a) ↔ Nonempty (x ≅ a))) ∧
    (∀ {P : Type u} [PartialOrder P] {a : P}, (∀ x, a ≤ x) →
      ∀ x : P, Nonempty (x ⟶ a) ↔ x = a) ∧
    -- Two elements that precede each other.
    ((∀ x, Twins.a ≤ x) ∧ Nonempty (Twins.b ⟶ Twins.a) ∧ Twins.b ≠ Twins.a) ∧
    -- Null objects, in general and among groups.
    (∀ {C : Type w} [Category.{v} C] {Z : C}, Null Z → ∀ X : C, ∃ f : X ⟶ Z, ∀ g : X ⟶ Z, g = f) ∧
    (∀ {Z X : GrpCat.{u}}, Null Z → ∀ (f : X ⟶ Z) (x : X), f.hom x = 1 ∧ ∀ z : Z, z = 1) := by
  refine ⟨fun Z => ⟨initialSet Z, fun h X f => ⟨fun x => ?_⟩⟩, arrowsToMinimum,
    fun min x => ⟨fun ⟨f⟩ => le_antisymm (leOfHom f) (min x), fun h => ⟨eqToHom h⟩⟩,
    ⟨fun _ => trivial, ⟨homOfLE trivial⟩, Twins.noConfusion⟩, fun h => h.2, fun {Z X} h f x => ?_⟩
  · exact ((initialSet Z).mp h).false (f x)
  · have one : ∀ z : Z, z = 1 := (trivialGroupExamples.1 Z).2.2.mpr h
    exact ⟨one _, one⟩

/-! ### The examples of the exercise -/

/-- The integers, ordered by divisibility. -/
structure Div where
  val : ℤ

instance : Preorder Div where
  le m n := m.val ∣ n.val
  le_refl m := dvd_refl m.val
  le_trans _ _ _ := dvd_trans

/-- x.cat.terminal.arrows-to-initial.solution, part (a). -/
theorem pointedPart (B : Pointed.{u}) :
    (Initial B ↔ ∀ x : B, x = B.point) ∧
      (Initial B → ∀ X : Pointed.{u}, ∃ f : X ⟶ B, ∀ g : X ⟶ B, g = f) := by
  have only : Initial B → ∀ x : B, x = B.point := by
    intro h x
    -- Compare with the pointed set O that has one element.
    let O : Pointed.{u} := ⟨PUnit, .unit⟩
    have null : Null O := pointedNull O fun _ => rfl
    obtain ⟨f, _⟩ := h O
    obtain ⟨g, _⟩ := null.1 B
    have home : f ≫ g = 𝟙 B := sameFrom h _ _
    calc
      x = (𝟙 B : B ⟶ B).toFun x := rfl
      _ = g.toFun (f.toFun x) := by rw [← home]; rfl
      _ = g.toFun (f.toFun B.point) := rfl
      _ = (𝟙 B : B ⟶ B).toFun B.point := by rw [← home]; rfl
      _ = B.point := rfl
  exact ⟨⟨only, fun h => (pointedNull B h).1⟩, fun h => (pointedNull B (only h)).2⟩

/-- x.cat.terminal.arrows-to-initial.solution, part (b). -/
theorem divisibilityPart :
    (∀ m : Div, Initial m ↔ m.val = 1 ∨ m.val = -1) ∧
    (∀ n : Div, (Nonempty (n ⟶ ⟨1⟩) ↔ n.val = 1 ∨ n.val = -1) ∧
      (Nonempty (n ⟶ ⟨-1⟩) ↔ n.val = 1 ∨ n.val = -1)) ∧
    (⟨-1⟩ : Div) ≠ ⟨1⟩ ∧ (∀ f : (⟨-1⟩ : Div) ⟶ ⟨1⟩, IsIso f) ∧
      ∀ f : (⟨1⟩ : Div) ⟶ ⟨-1⟩, IsIso f := by
  have units (n : ℤ) (h : n ∣ 1) : n = 1 ∨ n = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one h)
  have divides {n : ℤ} (h : n = 1 ∨ n = -1) (k : ℤ) : n ∣ k := by
    rcases h with rfl | rfl
    · exact one_dvd k
    · exact ⟨-k, by ring⟩
  -- An integer divides −1 exactly when it divides 1.
  have sign (n : ℤ) : n ∣ -1 ↔ n ∣ 1 := dvd_neg
  refine ⟨fun m => ?_, fun n => ⟨⟨fun ⟨f⟩ => units _ (leOfHom f),
    fun h => ⟨homOfLE (divides h 1)⟩⟩, ⟨fun ⟨f⟩ => units _ ((sign _).mp (leOfHom f)),
    fun h => ⟨homOfLE ((sign _).mpr (divides h 1))⟩⟩⟩, fun h => ?_, fun f => ?_, fun f => ?_⟩
  · rw [initial_iff]
    exact ⟨fun h => units _ (h ⟨1⟩), fun h y => divides h y.val⟩
  · exact absurd (congrArg Div.val h) (by decide)
  · have back : (⟨1⟩ : Div) ⟶ ⟨-1⟩ := homOfLE (one_dvd _)
    exact ⟨back, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have back : (⟨-1⟩ : Div) ⟶ ⟨1⟩ := homOfLE (divides (.inr rfl) 1)
    exact ⟨back, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- cat.ends-examples.algebras.proof step 2, also part (c) of
x.cat.terminal.arrows-to-initial.solution. Multiples are moved out of a product. -/
theorem multiples {R : Type u} [Ring R] (m n : ℤ) :
    (m • (1 : R)) * (n • (1 : R)) = (m * n) • (1 : R) := by
  have out (b : R) : (m • (1 : R)) * b = m • (1 * b) := map_zsmul (AddMonoidHom.mulRight b) m 1
  calc
    (m • (1 : R)) * (n • (1 : R)) = m • (1 * (n • (1 : R))) := out _
    _ = m • (n • (1 : R)) := by rw [one_mul]
    _ = (m * n) • (1 : R) := (mul_zsmul 1 m n).symm

/-- x.cat.terminal.arrows-to-initial.solution, part (c), the first claim, and
cat.ends-examples.algebras.proof steps 1 and 2. Rings in any universe. -/
theorem integersInitial (R : Type u) [Ring R] :
    ∃ f : ℤ →+* R, (∀ n : ℤ, f n = n • (1 : R)) ∧ ∀ g : ℤ →+* R, g = f := by
  let f : ℤ →+* R :=
    { toFun := fun n => n • (1 : R)
      map_one' := one_zsmul 1
      map_zero' := zero_zsmul 1
      map_add' := fun m n => add_zsmul 1 m n
      map_mul' := fun m n => (multiples m n).symm }
  refine ⟨f, fun _ => rfl, fun g => RingHom.ext fun n => ?_⟩
  -- The value at 1 fixes a homomorphism of additive groups.
  calc
    g n = g (n • (1 : ℤ)) := by rw [smul_eq_mul, mul_one]
    _ = n • g 1 := map_zsmul g n 1
    _ = n • (1 : R) := by rw [map_one]

/-- x.cat.terminal.arrows-to-initial.solution, part (c), the counts. -/
theorem counts :
    IsEmpty (ZMod 6 →+* ℤ) ∧
    ((∀ g : ℤ × ℤ →+* ℤ, g = RingHom.fst ℤ ℤ ∨ g = RingHom.snd ℤ ℤ) ∧
      RingHom.fst ℤ ℤ ≠ RingHom.snd ℤ ℤ) ∧
    (∀ k : ℤ, (Polynomial.evalRingHom k) Polynomial.X = k) ∧
    ∀ g : Polynomial ℤ →+* ℤ, g = Polynomial.evalRingHom (g Polynomial.X) := by
  refine ⟨⟨fun g => ?_⟩, ⟨fun g => ?_, fun h => ?_⟩, fun k => ?_, fun g => ?_⟩
  · -- The sum of six terms 1 is 0.
    have six : (6 : ZMod 6) = 0 := by decide
    have image : (6 : ℤ) = 0 := by
      calc
        (6 : ℤ) = g 6 := (map_ofNat g 6).symm
        _ = g 0 := by rw [six]
        _ = 0 := map_zero g
    omega
  · let a : ℤ × ℤ := (1, 0)
    let b : ℤ × ℤ := (0, 1)
    have square : g a * g a = g a := (map_mul g a a).symm
    have total : g a + g b = 1 := by
      rw [← map_add]
      exact map_one g
    have formula (m n : ℤ) : g (m, n) = m * g a + n * g b := by
      have split : ((m, n) : ℤ × ℤ) = m • a + n • b := by simp [a, b]
      rw [split, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
    have either : g a = 0 ∨ g a = 1 := by
      have : g a * (g a - 1) = 0 := by linear_combination square
      rcases mul_eq_zero.mp this with h | h
      · exact .inl h
      · exact .inr (by omega)
    rcases either with h | h
    · right
      ext ⟨m, n⟩
      have hb : g b = 1 := by omega
      rw [formula, h, hb]
      simp
    · left
      ext ⟨m, n⟩
      have hb : g b = 0 := by omega
      rw [formula, h, hb]
      simp
  · exact absurd (DFunLike.congr_fun h ((1, 0) : ℤ × ℤ)) (by decide)
  · exact Polynomial.eval_X
  · -- Constants go to themselves, and then the value at x decides.
    obtain ⟨_, _, only⟩ := integersInitial ℤ
    have constants : g.comp Polynomial.C = RingHom.id ℤ := (only _).trans (only _).symm
    apply RingHom.ext
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | monomial n c =>
      have value : g (Polynomial.C c) = c := DFunLike.congr_fun constants c
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, value]
      simp

/-- x.cat.terminal.arrows-to-initial.solution, part (d). -/
theorem notMonic (T : RingCat.{0}) (one : ∀ x : T, x = 0) :
    Terminal T ∧ ∀ f : RingCat.of ℤ ⟶ T, ¬ Mono f := by
  have terminal : Terminal T := by
    intro R
    refine ⟨RingCat.ofHom
      { toFun := fun _ => 0
        map_one' := (one 1).symm
        map_zero' := rfl
        map_add' := fun _ _ => (one _).symm
        map_mul' := fun _ _ => (one _).symm }, fun g => RingCat.hom_ext (RingHom.ext fun x => ?_)⟩
    exact (one _).trans (one _).symm
  refine ⟨terminal, fun f mono => ?_⟩
  -- Two arrows from ℤ × ℤ.
  have same := (monicIntoTerminal terminal f).mp mono (RingCat.of (ℤ × ℤ))
    (RingCat.ofHom (RingHom.fst ℤ ℤ)) (RingCat.ofHom (RingHom.snd ℤ ℤ))
  exact counts.2.1.2 (congrArg RingCat.Hom.hom same)

/-- x.cat.terminal.arrows-to-initial.solution, all parts. -/
theorem arrowsToInitialSolution :
    (∀ B : Pointed.{u}, (Initial B ↔ ∀ x : B, x = B.point) ∧
      (Initial B → ∀ X : Pointed.{u}, ∃ f : X ⟶ B, ∀ g : X ⟶ B, g = f)) ∧
    ((∀ m : Div, Initial m ↔ m.val = 1 ∨ m.val = -1) ∧
      (∀ n : Div, (Nonempty (n ⟶ ⟨1⟩) ↔ n.val = 1 ∨ n.val = -1) ∧
        (Nonempty (n ⟶ ⟨-1⟩) ↔ n.val = 1 ∨ n.val = -1)) ∧
      (⟨-1⟩ : Div) ≠ ⟨1⟩ ∧ (∀ f : (⟨-1⟩ : Div) ⟶ ⟨1⟩, IsIso f) ∧
        ∀ f : (⟨1⟩ : Div) ⟶ ⟨-1⟩, IsIso f) ∧
    (∀ (R : Type u) [Ring R], ∃ f : ℤ →+* R, (∀ n : ℤ, f n = n • (1 : R)) ∧
      ∀ g : ℤ →+* R, g = f) ∧
    Initial (RingCat.of ℤ) ∧
    (IsEmpty (ZMod 6 →+* ℤ) ∧
      ((∀ g : ℤ × ℤ →+* ℤ, g = RingHom.fst ℤ ℤ ∨ g = RingHom.snd ℤ ℤ) ∧
        RingHom.fst ℤ ℤ ≠ RingHom.snd ℤ ℤ) ∧
      (∀ k : ℤ, (Polynomial.evalRingHom k) Polynomial.X = k) ∧
      ∀ g : Polynomial ℤ →+* ℤ, g = Polynomial.evalRingHom (g Polynomial.X)) ∧
    (∀ T : RingCat.{0}, (∀ x : T, x = 0) →
      Terminal T ∧ ∀ f : RingCat.of ℤ ⟶ T, ¬ Mono f) := by
  refine ⟨pointedPart, divisibilityPart, fun R _ => integersInitial R, fun R => ?_, counts,
    notMonic⟩
  obtain ⟨f, _, only⟩ := integersInitial R
  exact ⟨RingCat.ofHom f, fun g => RingCat.hom_ext (only g.hom)⟩

end Arche.Lessons.Category.TerminalObjects

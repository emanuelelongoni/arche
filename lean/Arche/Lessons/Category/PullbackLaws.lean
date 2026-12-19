import Arche.Lessons.Category.LimitCones
import Arche.Lessons.Category.ProductExamples
import Arche.Lessons.Category.PullbackForms
import Arche.Lessons.Category.SubobjectMeets
import Arche.Lessons.Category.Universal

/-!
Uniqueness of pullbacks, and pullbacks of isomorphisms, of monic arrows and of subsets (issue 511). In
Lean, `f ≫ g` is the prose `g ∘ f`. `Pullback f g p q` is the textbook condition of `Universal`: the
square commutes, and every commuting pair has exactly one factor. Mathlib's pullbacks are not used. A
subset is a term of `Set`, and the set of its elements is the subtype.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.PullbackLaws

open CategoryTheory Arche.Lessons.Category.Universal IsomorphismRules LimitCones

universe v u w t

section General

variable {C : Type u} [Category.{v} C] {X Y Z P P' : C} {f : X ⟶ Z} {g : Y ⟶ Z}
  {p : P ⟶ X} {q : P ⟶ Y} {p' : P' ⟶ X} {q' : P' ⟶ Y}

/-! ### A pullback is a limit of its corner -/

/-- The three indices of a corner. -/
inductive Cor
  | left
  | right
  | corner

/-- Its two edges. -/
inductive CorEdge : Cor → Cor → Type
  | f : CorEdge .left .corner
  | g : CorEdge .right .corner

instance : Quiver.{0} Cor := ⟨CorEdge⟩

/-- The corner as a diagram. -/
def corner (f : X ⟶ Z) (g : Y ⟶ Z) : Diagram Cor C where
  obj | .left => X | .right => Y | .corner => Z
  map | .f => f | .g => g

/-- Three legs into the corner. -/
def cornerLegs (f : X ⟶ Z) (g : Y ⟶ Z) {T : C} (a : T ⟶ X) (b : T ⟶ Y) (c : T ⟶ Z) :
    ∀ j, T ⟶ (corner f g).obj j
  | .left => a
  | .right => b
  | .corner => c

/-- The equations of a cone over the corner. -/
theorem corner_cone (f : X ⟶ Z) (g : Y ⟶ Z) {T : C} (a : ∀ j, T ⟶ (corner f g).obj j) :
    Cone (corner f g) a ↔ a .left ≫ f = a .corner ∧ a .right ≫ g = a .corner :=
  ⟨fun h => ⟨h CorEdge.f, h CorEdge.g⟩, fun h _ _ e => match e with | .f => h.1 | .g => h.2⟩

/-- A limiting cone of cat.pullback.two-forms is a limit of the corner as a diagram. -/
theorem limiting_iff (c : PullbackForms.Cone f g P) :
    c.IsLimiting ↔ Limit (corner f g) (cornerLegs f g c.a c.b c.c) := by
  constructor
  · intro h
    refine ⟨(corner_cone f g _).mpr ⟨c.left, c.right⟩, fun S a ha => ?_⟩
    have eqs := (corner_cone f g a).mp ha
    obtain ⟨u, hu, only⟩ := h S ⟨a .left, a .right, a .corner, eqs.1, eqs.2⟩
    exact ⟨u, fun | .left => hu.1 | .right => hu.2.1 | .corner => hu.2.2,
      fun w hw => only w ⟨hw .left, hw .right, hw .corner⟩⟩
  · intro h S s
    obtain ⟨u, hu, only⟩ := h.mediate S (cornerLegs f g s.a s.b s.c)
      ((corner_cone f g _).mpr ⟨s.left, s.right⟩)
    exact ⟨u, ⟨hu .left, hu .right, hu .corner⟩, fun w hw =>
      only w fun | .left => hw.1 | .right => hw.2.1 | .corner => hw.2.2⟩

/-- A pullback is a universal square of cat.pullback.two-forms. -/
theorem universal_iff (s : PullbackForms.Square f g P) :
    Pullback f g s.a s.b ↔ s.IsUniversal :=
  ⟨fun h S t => h.mediate S t.a t.b t.comm, fun h => ⟨s.comm, fun S a b e => h S ⟨a, b, e⟩⟩⟩

/-- cat.pullback-laws.unique.proof step 1. With the diagonal as third leg, a pullback is a limit of the
corner, and conversely. This is clause 3 of cat.pullback.two-forms. -/
theorem pullback_iff_limit (f : X ⟶ Z) (g : Y ⟶ Z) (p : P ⟶ X) (q : P ⟶ Y) :
    Pullback f g p q ↔ Limit (corner f g) (cornerLegs f g p q (p ≫ f)) := by
  have passage (comm : p ≫ f = q ≫ g) :
      Pullback f g p q ↔ Limit (corner f g) (cornerLegs f g p q (p ≫ f)) := by
    let s : PullbackForms.Square f g P := ⟨p, q, comm⟩
    calc
      Pullback f g p q ↔ s.IsUniversal := universal_iff s
      _ ↔ s.complete.IsLimiting := (PullbackForms.two_forms f g).2.2.2.1 P s
      _ ↔ _ := limiting_iff s.complete
  constructor
  · exact fun h => (passage h.comm).mp h
  · intro h
    have comm : q ≫ g = p ≫ f := ((corner_cone f g _).mp h.cone).2
    exact (passage comm.symm).mpr h

/-! ### cat.pullback-laws.unique -/

/-- cat.pullback-laws.unique.proof. The last clause is the remark on the second equation: the first one
gives it only after `g`. -/
theorem unique (h : Pullback f g p q) (h' : Pullback f g p' q') :
    (∃ x : P' ⟶ P, (x ≫ p = p' ∧ x ≫ q = q') ∧ IsIso x ∧
      ∀ y : P' ⟶ P, y ≫ p = p' → y ≫ q = q' → y = x) ∧
    ∀ y : P' ⟶ P, y ≫ p = p' → (y ≫ q) ≫ g = q' ≫ g := by
  -- Step 1. Pullbacks are limits.
  have lim := (pullback_iff_limit f g p q).mp h
  have lim' := (pullback_iff_limit f g p' q').mp h'
  -- Step 2. Compare the limits.
  obtain ⟨x, hx, iso, only⟩ := uniqueArrow lim lim'
  -- Step 3. The third equation follows from the first.
  have third (y : P' ⟶ P) (hy : y ≫ p = p') : y ≫ (p ≫ f) = p' ≫ f := by
    rw [← Category.assoc, hy]
  refine ⟨⟨x, ⟨hx .left, hx .right⟩, iso, fun y hp hq =>
    only y fun | .left => hp | .right => hq | .corner => third y hp⟩, fun y hy => ?_⟩
  rw [Category.assoc, ← h.comm, third y hy, h'.comm]

/-! ### cat.pullback-laws.copy -/

/-- cat.pullback-laws.copy.proof. The arrow `i` goes from the new vertex to the old one. -/
theorem copy (h : Pullback f g p q) (i : P' ⟶ P) (iso : IsIso i) :
    Pullback f g (i ≫ p) (i ≫ q) := by
  obtain ⟨i', inv⟩ := (isIso_iff i).mp iso
  -- Step 1. The square commutes.
  refine ⟨by rw [Category.assoc, Category.assoc, h.comm], fun T a b e => ?_⟩
  -- Step 2. Every commuting pair factors once.
  obtain ⟨x, hx, only⟩ := h.mediate T a b e
  have test (y : T ⟶ P') : (y ≫ i ≫ p = a ∧ y ≫ i ≫ q = b) ↔ y = x ≫ i' := by
    calc
      (y ≫ i ≫ p = a ∧ y ≫ i ≫ q = b) ↔ y ≫ i = x := by
        rw [← Category.assoc, ← Category.assoc]
        exact ⟨only _, fun same => by rw [same]; exact hx⟩
      _ ↔ y = x ≫ i' := by
        constructor
        · rintro rfl
          rw [Category.assoc, inv.1, Category.comp_id]
        · rintro rfl
          rw [Category.assoc, inv.2, Category.comp_id]
  exact ⟨x ≫ i', (test _).mpr rfl, fun y hy => (test y).mp hy⟩

/-- cat.pullback-laws.copy, the paragraph on the direction of `i`. -/
theorem copyBack (h : Pullback f g p q) (k : P ⟶ P') (iso : IsIso k) (hp : k ≫ p' = p)
    (hq : k ≫ q' = q) : Pullback f g p' q' := by
  obtain ⟨i, inv⟩ := (isIso_iff k).mp iso
  have first : p' = i ≫ p := by rw [← hp, ← Category.assoc, inv.2, Category.id_comp]
  have second : q' = i ≫ q := by rw [← hq, ← Category.assoc, inv.2, Category.id_comp]
  rw [first, second]
  exact copy h i ((isIso_iff i).mpr ⟨k, inv.2, inv.1⟩)

/-- cat.pullback-laws.copy, both directions. -/
theorem copies (h : Pullback f g p q) :
    (∀ i : P' ⟶ P, IsIso i → Pullback f g (i ≫ p) (i ≫ q)) ∧
    ∀ (k : P ⟶ P') (p' : P' ⟶ X) (q' : P' ⟶ Y), IsIso k → k ≫ p' = p → k ≫ q' = q →
      Pullback f g p' q' :=
  ⟨copy h, fun k _ _ => copyBack h k⟩

/-! ### cat.pullback-laws.isomorphism -/

/-- cat.pullback-laws.isomorphism.proof steps 1 and 2. -/
theorem onSource {g' : Z ⟶ Y} (inv : Inverse g g') (f : X ⟶ Z) :
    Pullback f g (𝟙 X) (f ≫ g') := by
  -- Step 1. The square commutes.
  refine ⟨by rw [Category.assoc, inv.2, Category.comp_id, Category.id_comp], fun T a b e => ?_⟩
  -- Step 2. The arrow to `Y` is forced.
  have forced : b = a ≫ f ≫ g' := by
    calc
      b = (b ≫ g) ≫ g' := by rw [Category.assoc, inv.1, Category.comp_id]
      _ = (a ≫ f) ≫ g' := by rw [e]
      _ = a ≫ f ≫ g' := Category.assoc _ _ _
  exact ⟨a, ⟨Category.comp_id a, forced.symm⟩, fun x hx => (Category.comp_id x).symm.trans hx.1⟩

/-- cat.pullback-laws.isomorphism.proof, both clauses. -/
theorem isomorphism (f : X ⟶ Z) (g : Y ⟶ Z) (iso : IsIso g) :
    (∃ g' : Z ⟶ Y, Inverse g g' ∧ Pullback f g (𝟙 X) (f ≫ g')) ∧
    ∀ {P : C} (p : P ⟶ X) (q : P ⟶ Y), Pullback f g p q → IsIso p := by
  obtain ⟨g', inv⟩ := (isIso_iff g).mp iso
  refine ⟨⟨g', inv, onSource inv f⟩, fun p q h => ?_⟩
  -- Step 3. Any other pullback is compared with this one.
  obtain ⟨x, ⟨hx, _⟩, isoX, _⟩ := (unique (onSource inv f) h).1
  have same : p = x := hx.symm.trans (Category.comp_id x)
  rw [same]
  exact isoX

/-! ### cat.pullback-laws.monic -/

/-- cat.pullback-laws.monic.proof. Steps 1 and 2 are `SubobjectMeets.leg_mono`, which uses the uniqueness
half of the universal property only. -/
theorem monic (h : Pullback f g p q) (hg : Mono g) : Mono p :=
  SubobjectMeets.leg_mono h.comm h.unique hg

/-- cat.pullback-laws.one-leg, the remarks. There is an isomorphism that respects `p`, and if `p` is
monic, in particular if `g` is monic, there is only one arrow that does. -/
theorem oneLegRemarks (h : Pullback f g p q) (h' : Pullback f g p' q') :
    (∃ x : P' ⟶ P, IsIso x ∧ x ≫ p = p') ∧
    (Mono p → ∀ x y : P' ⟶ P, x ≫ p = p' → y ≫ p = p' → x = y) ∧ (Mono g → Mono p) := by
  obtain ⟨x, hx, iso, _⟩ := (unique h h').1
  exact ⟨⟨x, iso, hx.1⟩, fun mono x y ex ey => mono.right_cancellation x y (ex.trans ey.symm),
    monic h⟩

/-! ### cat.pullback-laws.monic-test -/

/-- cat.pullback-laws.monic-test.proof step 1. -/
theorem twoIdentities {T : C} (a b : T ⟶ X) :
    ((∃ x : T ⟶ X, x ≫ 𝟙 X = a ∧ x ≫ 𝟙 X = b) ↔ a = b) ∧
    ∀ x y : T ⟶ X, x ≫ 𝟙 X = a ∧ x ≫ 𝟙 X = b → y ≫ 𝟙 X = a ∧ y ≫ 𝟙 X = b → x = y := by
  refine ⟨⟨fun ⟨x, hx⟩ => hx.1.symm.trans hx.2, fun e => ⟨a, Category.comp_id a,
    (Category.comp_id a).trans e⟩⟩, fun x y hx hy => ?_⟩
  rw [Category.comp_id] at hx hy
  exact hx.1.trans hy.1.symm

/-- cat.pullback-laws.monic-test.proof. -/
theorem monicTest (f : X ⟶ Y) : Mono f ↔ Pullback f f (𝟙 X) (𝟙 X) := by
  constructor
  · -- Step 2.
    intro mono
    refine ⟨rfl, fun T a b e => ?_⟩
    have same : a = b := mono.right_cancellation a b e
    obtain ⟨x, hx⟩ := (twoIdentities a b).1.mpr same
    exact ⟨x, hx, fun y hy => (twoIdentities a b).2 y x hy hx⟩
  · -- Step 3.
    intro h
    exact ⟨fun a b e => (twoIdentities a b).1.mp (h.mediate _ a b e).exists⟩

end General

/-! ### Sets -/

section Sets

/-- A square of functions with its universal property is a pullback in the category of sets. -/
theorem ofFunctions {X Y Z P : Type u} {f : X → Z} {g : Y → Z} {p : P → X} {q : P → Y}
    (comm : f ∘ p = g ∘ q)
    (mediate : ∀ (T : Type u) (a : T → X) (b : T → Y), f ∘ a = g ∘ b →
      ∃! m : T → P, p ∘ m = a ∧ q ∘ m = b) : Pullback (↾f) (↾g) (↾p) (↾q) := by
  refine ⟨ConcreteCategory.hom_ext _ _ (congrFun comm), fun S a b h => ?_⟩
  obtain ⟨m, ⟨one, two⟩, only⟩ := mediate S (fun s => a s) (fun s => b s) (funext (types_congr_hom h))
  refine ⟨↾m, ⟨ConcreteCategory.hom_ext _ _ (congrFun one),
    ConcreteCategory.hom_ext _ _ (congrFun two)⟩, ?_⟩
  rintro n ⟨one', two'⟩
  have same : (fun z => n z) = m :=
    only _ ⟨funext (types_congr_hom one'), funext (types_congr_hom two')⟩
  exact ConcreteCategory.hom_ext _ _ (congrFun same)

/-- The set of matching pairs. -/
abbrev Pairs {X : Type u} {Y : Type v} {Z : Type w} (f : X → Z) (g : Y → Z) : Type (max u v) :=
  {z : X × Y // f z.1 = g z.2}

/-- cat.pullback-laws.monic-test, the remark on sets. -/
theorem injectivePairs {X : Type u} {Y : Type v} (f : X → Y) :
    (∀ x, f x = f x) ∧ (Function.Injective f → (∀ z : Pairs f f, z.1.1 = z.1.2) ∧
      Function.Bijective (fun x => ⟨(x, x), rfl⟩ : X → Pairs f f)) := by
  refine ⟨fun _ => rfl, fun inj => ?_⟩
  have equal (z : Pairs f f) : z.1.1 = z.1.2 := inj z.2
  exact ⟨equal, fun x y h => congrArg (fun z : Pairs f f => z.1.1) h,
    fun z => ⟨z.1.1, Subtype.ext (Prod.ext rfl (equal z))⟩⟩

/-- The restriction `f_B` of `f` to the inverse image of `B`. -/
def restrict {X : Type u} {Y : Type v} (f : X → Y) (B : Set Y) (x : f ⁻¹' B) : B := ⟨f x.1, x.2⟩

/-- cat.pullback-laws.sets.proof step 1, for test sets in any universe. The first leg of a commuting pair
takes its values in the inverse image. -/
theorem inverseImage {X : Type u} {Y : Type v} (f : X → Y) (B : Set Y) :
    f ∘ (Subtype.val : f ⁻¹' B → X) = Subtype.val ∘ restrict f B ∧
    ∀ (T : Type w) (a : T → X) (b : T → B), f ∘ a = Subtype.val ∘ b →
      (∀ s, a s ∈ f ⁻¹' B) ∧
      ∃! m : T → f ⁻¹' B, Subtype.val ∘ m = a ∧ restrict f B ∘ m = b := by
  refine ⟨rfl, fun T a b e => ?_⟩
  have lands (s : T) : a s ∈ f ⁻¹' B := by
    have value : f (a s) = (b s).1 := congrFun e s
    change f (a s) ∈ B
    rw [value]
    exact (b s).2
  refine ⟨lands, fun s => ⟨a s, lands s⟩, ⟨rfl, funext fun s => Subtype.ext (congrFun e s)⟩, ?_⟩
  rintro m ⟨first, _⟩
  exact funext fun s => Subtype.ext (congrFun first s)

/-- cat.pullback-laws.sets.proof step 1 in the category of sets. -/
theorem inverseImagePullback {X Y : Type u} (f : X → Y) (B : Set Y) :
    Pullback (↾f) (↾(Subtype.val : B → Y)) (↾(Subtype.val : f ⁻¹' B → X)) (↾restrict f B) :=
  ofFunctions (inverseImage.{u, u, u} f B).1 fun T a b e => ((inverseImage f B).2 T a b e).2

/-- cat.pullback-laws.sets.proof step 2. The inverse image of the whole target is the source. -/
theorem wholeTarget {X Y : Type u} (f : X → Y) :
    f ⁻¹' Set.univ = Set.univ ∧ Pullback (↾f) (𝟙 Y) (𝟙 X) (↾f) := by
  have whole : f ⁻¹' Set.univ = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_univ (f x)
  refine ⟨whole, ofFunctions (g := id) (p := id) rfl fun T a b e => ?_⟩
  obtain ⟨_, m, ⟨first, second⟩, only⟩ :=
    (inverseImage f Set.univ).2 T a (fun s => ⟨b s, trivial⟩) e
  refine ⟨Subtype.val ∘ m, ⟨first, funext fun s => congrArg Subtype.val (congrFun second s)⟩, ?_⟩
  rintro n ⟨one, _⟩
  exact one.trans first.symm

/-- The inclusion of one subset into a larger one. -/
def into {Z : Type u} {X Y : Set Z} (h : X ⊆ Y) (x : X) : Y := ⟨x.1, h x.2⟩

/-- cat.pullback-laws.sets.proof step 3. The inverse image of `Y` along the inclusion of `X` is the
intersection. In Lean the first is a subset of `X` and the second one of `Z`, so they are matched. -/
def meetMatch {Z : Type u} (X Y : Set Z) :
    ↥(X ∩ Y) ≃ ↥((Subtype.val : X → Z) ⁻¹' Y) where
  toFun z := ⟨⟨z.1, z.2.1⟩, z.2.2⟩
  invFun z := ⟨z.1.1, z.1.2, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem intersection {Z : Type u} (X Y : Set Z) :
    Pullback (↾(Subtype.val : X → Z)) (↾(Subtype.val : Y → Z))
      (↾into (Set.inter_subset_left : X ∩ Y ⊆ X)) (↾into (Set.inter_subset_right : X ∩ Y ⊆ Y)) := by
  have iso : IsIso (↾(meetMatch X Y)) := (isoSets _).mpr (meetMatch X Y).bijective
  exact copy (inverseImagePullback (Subtype.val : X → Z) Y) (↾(meetMatch X Y)) iso

/-- The same for test sets in any universe. -/
theorem intersectionFunctions {Z : Type u} (X Y : Set Z) (T : Type w) (a : T → X) (b : T → Y)
    (e : (Subtype.val : X → Z) ∘ a = Subtype.val ∘ b) :
    ∃! m : T → ↥(X ∩ Y), into Set.inter_subset_left ∘ m = a ∧
      into Set.inter_subset_right ∘ m = b := by
  obtain ⟨_, m, ⟨first, second⟩, only⟩ := (inverseImage (Subtype.val : X → Z) Y).2 T a b e
  refine ⟨(meetMatch X Y).symm ∘ m, ⟨first, second⟩, ?_⟩
  rintro n ⟨one, two⟩
  have same := only (meetMatch X Y ∘ n) ⟨one, two⟩
  rw [← same]
  rfl

/-- cat.pullback-laws.sets.proof step 4. The graph of the restriction, with its inverse. -/
theorem graphPairs {X : Type u} {Y : Type v} (f : X → Y) (B : Set Y) :
    ∃ (there : f ⁻¹' B → Pairs f (Subtype.val : B → Y)) (back : Pairs f (Subtype.val : B → Y) → f ⁻¹' B),
      (∀ x, (there x).1 = (x.1, ⟨f x.1, x.2⟩)) ∧ (∀ z, (back z).1 = z.1.1) ∧
      Function.LeftInverse back there ∧ Function.RightInverse back there ∧
      ∀ x, (there x).1.1 = x.1 ∧ (there x).1.2 = restrict f B x := by
  have lands (z : Pairs f (Subtype.val : B → Y)) : z.1.1 ∈ f ⁻¹' B := by
    change f z.1.1 ∈ B
    rw [z.2]
    exact z.1.2.2
  refine ⟨fun x => ⟨(x.1, ⟨f x.1, x.2⟩), rfl⟩, fun z => ⟨z.1.1, lands z⟩, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun z => ?_, fun _ => ⟨rfl, rfl⟩⟩
  exact Subtype.ext (Prod.ext rfl (Subtype.ext z.2))

/-- cat.pullback-laws.sets.proof step 4, the intersection. -/
theorem diagonalPairs {Z : Type u} (X Y : Set Z) :
    ∃ (there : ↥(X ∩ Y) → Pairs (Subtype.val : X → Z) (Subtype.val : Y → Z))
      (back : Pairs (Subtype.val : X → Z) (Subtype.val : Y → Z) → ↥(X ∩ Y)),
      (∀ z, (there z).1 = (⟨z.1, z.2.1⟩, ⟨z.1, z.2.2⟩)) ∧ (∀ z, (back z).1 = z.1.1.1) ∧
      Function.LeftInverse back there ∧ Function.RightInverse back there ∧
      ∀ z, (there z).1.1 = into Set.inter_subset_left z ∧
        (there z).1.2 = into Set.inter_subset_right z := by
  obtain ⟨there, back, val, val', left, right, legs⟩ := graphPairs (Subtype.val : X → Z) Y
  refine ⟨there ∘ meetMatch X Y, (meetMatch X Y).symm ∘ back, fun z => val _, fun z => ?_, fun z => ?_,
    fun z => ?_, fun z => legs _⟩
  · exact congrArg Subtype.val (val' z)
  · exact congrArg (meetMatch X Y).symm (left _)
  · exact right z

/-- cat.pullback-laws.sets, the example. The remainder after division by 3. -/
def remainder (n : Fin 6) : Fin 3 := ⟨n.1 % 3, Nat.mod_lt _ (by decide)⟩

/-- cat.pullback-laws.sets, clauses 1 to 4, the example and disjoint subsets. The second conjunct is the
universal property in clauses 1 and 3 for test sets in any universe. -/
theorem sets :
    (∀ {X Y : Type u} (f : X → Y) (B : Set Y),
      Pullback (↾f) (↾(Subtype.val : B → Y)) (↾(Subtype.val : f ⁻¹' B → X)) (↾restrict f B)) ∧
    ((∀ {X : Type u} {Y : Type v} (f : X → Y) (B : Set Y) (T : Type w) (a : T → X) (b : T → B),
        f ∘ a = Subtype.val ∘ b →
          ∃! m : T → f ⁻¹' B, Subtype.val ∘ m = a ∧ restrict f B ∘ m = b) ∧
      ∀ {Z : Type u} (X Y : Set Z) (T : Type w) (a : T → X) (b : T → Y),
        (Subtype.val : X → Z) ∘ a = Subtype.val ∘ b →
          ∃! m : T → ↥(X ∩ Y), into Set.inter_subset_left ∘ m = a ∧
            into Set.inter_subset_right ∘ m = b) ∧
    (∀ {X Y : Type u} (f : X → Y),
      f ⁻¹' Set.univ = Set.univ ∧ Pullback (↾f) (𝟙 Y) (𝟙 X) (↾f)) ∧
    (∀ {Z : Type u} (X Y : Set Z),
      Pullback (↾(Subtype.val : X → Z)) (↾(Subtype.val : Y → Z))
        (↾into (Set.inter_subset_left : X ∩ Y ⊆ X))
        (↾into (Set.inter_subset_right : X ∩ Y ⊆ Y))) ∧
    ((∀ {X : Type u} {Y : Type v} (f : X → Y) (B : Set Y),
      ∃ (there : f ⁻¹' B → Pairs f (Subtype.val : B → Y))
        (back : Pairs f (Subtype.val : B → Y) → f ⁻¹' B),
        (∀ x, (there x).1 = (x.1, ⟨f x.1, x.2⟩)) ∧ (∀ z, (back z).1 = z.1.1) ∧
        Function.LeftInverse back there ∧ Function.RightInverse back there ∧
        ∀ x, (there x).1.1 = x.1 ∧ (there x).1.2 = restrict f B x) ∧
      ∀ {Z : Type u} (X Y : Set Z),
        ∃ (there : ↥(X ∩ Y) → Pairs (Subtype.val : X → Z) (Subtype.val : Y → Z))
          (back : Pairs (Subtype.val : X → Z) (Subtype.val : Y → Z) → ↥(X ∩ Y)),
          (∀ z, (there z).1 = (⟨z.1, z.2.1⟩, ⟨z.1, z.2.2⟩)) ∧ (∀ z, (back z).1 = z.1.1.1) ∧
          Function.LeftInverse back there ∧ Function.RightInverse back there ∧
          ∀ z, (there z).1.1 = into Set.inter_subset_left z ∧
            (there z).1.2 = into Set.inter_subset_right z) ∧
    (remainder ⁻¹' {0, 1} = {0, 1, 3, 4} ∧
      ∀ z : Fin 6 × Fin 3, (z.2 = 0 ∨ z.2 = 1) ∧ remainder z.1 = z.2 ↔
        z = (0, 0) ∨ z = (1, 1) ∨ z = (3, 0) ∨ z = (4, 1)) ∧
    ∀ {Z : Type u} (X Y : Set Z), X ∩ Y = ∅ →
      Pullback (P := PEmpty.{u + 1}) (↾(Subtype.val : X → Z)) (↾(Subtype.val : Y → Z))
        (↾(fun z => z.elim)) (↾(fun z => z.elim)) := by
  refine ⟨inverseImagePullback,
    ⟨fun f B T a b e => ((inverseImage f B).2 T a b e).2, intersectionFunctions⟩, wholeTarget, intersection, ⟨graphPairs, diagonalPairs⟩, ⟨?_, by decide⟩,
    fun X Y empty => ?_⟩
  · ext x
    change (remainder x = 0 ∨ remainder x = 1) ↔ x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4
    revert x
    decide
  · have none : IsEmpty ↥(X ∩ Y) := by
      rw [empty]
      exact ⟨fun z => z.2⟩
    have iso : IsIso (↾(fun z : PEmpty.{u + 1} => (z.elim : ↥(X ∩ Y)))) :=
      (isoSets _).mpr ⟨fun z => z.elim, fun z => none.elim z⟩
    refine copyBack (P := PEmpty.{u + 1}) (copy (intersection X Y) _ iso) (𝟙 _) inferInstance ?_ ?_ <;>
      exact ConcreteCategory.hom_ext _ _ fun z => z.elim

/-- cat.pullback-laws.monic, the remark that there is no converse. -/
theorem noConverse :
    ∃ (f : (PEmpty : Type) ⟶ (PUnit : Type)) (g : Bool ⟶ (PUnit : Type)) (q : (PEmpty : Type) ⟶ Bool),
      Pullback f g (𝟙 _) q ∧ Mono (𝟙 (PEmpty : Type)) ∧ ¬ Mono g := by
  refine ⟨↾(fun z => z.elim), ↾(fun _ => PUnit.unit), ↾(fun z => z.elim),
    ofFunctions (p := id) (funext fun z => z.elim) fun T a b _ =>
      ⟨a, ⟨rfl, funext fun s => (a s).elim⟩, fun m hm => hm.1⟩, inferInstance, fun mono => ?_⟩
  exact Bool.noConfusion ((Cancellation.monoSet _).mp mono (a₁ := true) (a₂ := false) rfl)

/-! ### cat.pullback-laws.one-leg -/

/-- The only function to a set with one element. -/
def toPoint (A : Type) : A → PUnit := fun _ => PUnit.unit

/-- cat.pullback-laws.one-leg.witness. -/
theorem oneLegWitness :
    -- Step 1. A pullback.
    Pullback (↾toPoint PUnit) (↾toPoint Bool) (↾toPoint Bool) (𝟙 Bool) ∧
    -- Step 2. Every function respects `p`, and exactly two of them are isomorphisms.
    ((∀ x : Bool ⟶ Bool, x ≫ ↾toPoint Bool = ↾toPoint Bool) ∧
      ∃ x y : Bool ≅ Bool, x ≠ y ∧ ∀ z : Bool ≅ Bool, z = x ∨ z = y) ∧
    -- Step 3. The other leg leaves the identity.
    (∀ x : Bool ⟶ Bool, x ≫ 𝟙 Bool = 𝟙 Bool → x = 𝟙 Bool) ∧
    -- The claim fails.
    ¬ ∀ {X Y Z P P' : Type} (f : X ⟶ Z) (g : Y ⟶ Z) (p : P ⟶ X) (q : P ⟶ Y) (p' : P' ⟶ X) (q' : P' ⟶ Y),
      Pullback f g p q → Pullback f g p' q' → ∃! x : P' ≅ P, x.hom ≫ p = p' := by
  have pull : Pullback (↾toPoint PUnit) (↾toPoint Bool) (↾toPoint Bool) (𝟙 Bool) :=
    ofFunctions (q := id) rfl fun T a b _ => ⟨b, ⟨rfl, rfl⟩, fun m hm => hm.2⟩
  have all (x : Bool ⟶ Bool) : x ≫ ↾toPoint Bool = ↾toPoint Bool := rfl
  let swap : Bool ≅ Bool := ⟨↾not, ↾not, ConcreteCategory.hom_ext _ _ Bool.not_not,
    ConcreteCategory.hom_ext _ _ Bool.not_not⟩
  have different : Iso.refl Bool ≠ swap := fun e =>
    Bool.noConfusion (types_congr_hom (congrArg Iso.hom e) true)
  have two (z : Bool ≅ Bool) : z = Iso.refl Bool ∨ z = swap := by
    have inj : Function.Injective z.hom := ((isoSets z.hom).mp inferInstance).1
    have apart : z.hom true ≠ z.hom false := fun e => Bool.noConfusion (inj e)
    cases ht : z.hom true with
    | true =>
      have hf : z.hom false = false := by
        cases hf : z.hom false with
        | false => rfl
        | true => exact absurd (ht.trans hf.symm) apart
      exact Or.inl (Iso.ext (ConcreteCategory.hom_ext _ _ fun | true => ht | false => hf))
    | false =>
      have hf : z.hom false = true := by
        cases hf : z.hom false with
        | true => rfl
        | false => exact absurd (ht.trans hf.symm) apart
      exact Or.inr (Iso.ext (ConcreteCategory.hom_ext _ _ fun | true => ht | false => hf))
  refine ⟨pull, ⟨all, Iso.refl Bool, swap, different, two⟩,
    fun x hx => (Category.comp_id x).symm.trans hx, fun claim => ?_⟩
  exact different ((claim _ _ _ _ _ _ pull pull).unique (all _) (all _))

/-! ### cat.pullback-laws.objects-only -/

/-- cat.pullback-laws.objects-only, the second false claim. If the legs of both pullbacks formed
products, the vertices would be isomorphic, whatever the two corners are. -/
theorem wouldAgree {C : Type u} [Category.{v} C] {X Y P P' : C} {p : P ⟶ X} {q : P ⟶ Y} {p' : P' ⟶ X}
    {q' : P' ⟶ Y} (h : Product p q) (h' : Product p' q') : Nonempty (P ≅ P') :=
  ⟨(PairCodes.comparison h h').exists.choose⟩

/-- The function that picks an element of a set with two elements. -/
def pick (b : Bool) : PUnit → Bool := fun _ => b

/-- cat.pullback-laws.objects-only.witness. The elements 0 and 1 are `false` and `true`. -/
theorem objectsOnlyWitness :
    -- Step 1. The same element twice.
    (Pullback (↾pick false) (↾pick false) (↾Ferry.train (pick false) (pick false))
        (↾Ferry.sailing (pick false) (pick false)) ∧
      ∃! _z : Ferry.Tickets (pick false) (pick false), True) ∧
    -- Step 2. Two different elements.
    (Pullback (↾pick false) (↾pick true) (↾Ferry.train (pick false) (pick true))
        (↾Ferry.sailing (pick false) (pick true)) ∧
      IsEmpty (Ferry.Tickets (pick false) (pick true))) ∧
    -- Step 3. No two pullbacks of the two corners have isomorphic vertices.
    (∀ {P P' : Type} (p q : P ⟶ PUnit) (p' q' : P' ⟶ PUnit), Pullback (↾pick false) (↾pick false) p q →
      Pullback (↾pick false) (↾pick true) p' q' → IsEmpty (P ≅ P')) ∧
    (¬ ∀ {X Y Z P P' : Type} (f f' : X ⟶ Z) (g g' : Y ⟶ Z) (p : P ⟶ X) (q : P ⟶ Y) (p' : P' ⟶ X)
      (q' : P' ⟶ Y), Pullback f g p q → Pullback f' g' p' q' → Nonempty (P ≅ P')) ∧
    -- Step 4. The second pullback is no product.
    ¬ Product (↾Ferry.train (pick false) (pick true)) (↾Ferry.sailing (pick false) (pick true)) := by
  have first := ProductExamples.matching_pairs (pick false) (pick false)
  have second := ProductExamples.matching_pairs (pick false) (pick true)
  have one : ∃! _z : Ferry.Tickets (pick false) (pick false), True :=
    ⟨⟨(PUnit.unit, PUnit.unit), rfl⟩, trivial, fun _ _ => rfl⟩
  have none : IsEmpty (Ferry.Tickets (pick false) (pick true)) := ⟨fun z => Bool.noConfusion z.2⟩
  have apart {P P' : Type} (p q : P ⟶ PUnit) (p' q' : P' ⟶ PUnit)
      (h : Pullback (↾pick false) (↾pick false) p q) (h' : Pullback (↾pick false) (↾pick true) p' q') :
      IsEmpty (P ≅ P') := by
    obtain ⟨x, _⟩ := (unique h first).1
    obtain ⟨y, _⟩ := (unique second h').1
    exact ⟨fun i => none.false (y (i.hom (x one.exists.choose)))⟩
  refine ⟨⟨first, one⟩, ⟨second, none⟩, apart, fun claim => ?_, fun product => ?_⟩
  · obtain ⟨i⟩ := claim _ _ _ _ _ _ _ _ first second
    exact (apart _ _ _ _ first second).false i
  · obtain ⟨m, _⟩ := product PUnit (𝟙 _) (𝟙 _)
    exact none.false (m PUnit.unit)

end Sets

/-! ### The problems -/

/-- x.cat.pullback-laws.which-arrows.solution, parts (a) to (d). -/
theorem whichArrows {C : Type u} [Category.{v} C] :
    (∀ {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z), IsIso g →
      (∃ g' : Z ⟶ Y, Inverse g g' ∧ Pullback f g (𝟙 X) (f ≫ g')) ∧
      ∀ {P : C} (p : P ⟶ X) (q : P ⟶ Y), Pullback f g p q → IsIso p) ∧
    (∀ {X Y Z P : C} {f : X ⟶ Z} {g : Y ⟶ Z} {p : P ⟶ X} {q : P ⟶ Y}, Pullback f g p q → Mono g →
      Mono p) ∧
    (∀ {A B : C} (h : A ⟶ B), Mono h ↔ Pullback h h (𝟙 A) (𝟙 A)) ∧
    ∀ {X Y Z P P' : C} {f : X ⟶ Z} {g : Y ⟶ Z} {p : P ⟶ X} {q : P ⟶ Y}, Pullback f g p q →
      ∀ (p' : P' ⟶ X) (q' : P' ⟶ Y),
        (∀ i : P' ⟶ P, IsIso i → i ≫ p = p' → i ≫ q = q' → Pullback f g p' q') ∧
        ∀ i : P ⟶ P', IsIso i → i ≫ p' = p → i ≫ q' = q → Pullback f g p' q' := by
  refine ⟨isomorphism, monic, monicTest, fun h p' q' => ⟨?_, fun i => copyBack h i⟩⟩
  rintro i iso rfl rfl
  exact copy h i iso

/-- x.cat.pullback-laws.inverse-images.solution, parts (a) to (c). -/
theorem inverseImages :
    (∀ {X : Type u} {Y : Type v} (f : X → Y),
      f ⁻¹' Set.univ = Set.univ ∧
      ∃ (there : {z : X × Y // f z.1 = z.2} → f ⁻¹' Set.univ)
        (back : f ⁻¹' Set.univ → {z : X × Y // f z.1 = z.2}),
        (∀ z, (there z).1 = z.1.1) ∧ (∀ x, (back x).1 = (x.1, f x.1)) ∧
        Function.LeftInverse back there ∧ Function.RightInverse back there) ∧
    (∀ {X Y : Type u} (f : X → Y) (B : Set Y),
      (∀ (T : Type w) (c : T → X) (d : T → B), f ∘ c = Subtype.val ∘ d → ∀ s, c s ∈ f ⁻¹' B) ∧
      Pullback (↾f) (↾(Subtype.val : B → Y)) (↾(Subtype.val : f ⁻¹' B → X)) (↾restrict f B)) ∧
    ∀ {Z : Type u} (X Y : Set Z),
      Pullback (↾(Subtype.val : X → Z)) (↾(Subtype.val : Y → Z))
        (↾into (Set.inter_subset_left : X ∩ Y ⊆ X))
        (↾into (Set.inter_subset_right : X ∩ Y ⊆ Y)) ∧
      (X ∩ Y = ∅ → ∀ (T : Type w) (a : T → X) (b : T → Y),
        (Subtype.val : X → Z) ∘ a = Subtype.val ∘ b → IsEmpty T) := by
  refine ⟨fun {X Y} f => ⟨Set.eq_univ_of_forall fun _ => trivial, fun z => ⟨z.1.1, trivial⟩,
    fun x => ⟨(x.1, f x.1), rfl⟩, fun _ => rfl, fun _ => rfl, fun z => ?_, fun _ => rfl⟩,
    fun f B => ⟨fun T c d e => ((inverseImage f B).2 T c d e).1, inverseImagePullback f B⟩,
    fun X Y => ⟨intersection X Y, fun empty T a b e => ?_⟩⟩
  · exact Subtype.ext (Prod.ext rfl z.2)
  · obtain ⟨m, _⟩ := intersectionFunctions X Y T a b e
    exact ⟨fun s => by simpa [empty] using (m s).2⟩

end Arche.Lessons.Category.PullbackLaws

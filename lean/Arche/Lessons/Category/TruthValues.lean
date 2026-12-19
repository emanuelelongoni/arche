import Arche.Lessons.Category.Classifiers
import Arche.Lessons.Category.FunctionCategories
import Arche.Lessons.Category.InitialInClosed

/-!
The least subobject, false and negation (issue 521). In Lean, `f ≫ g` is the prose `g ∘ f`. The initial
object is any object with the textbook property, and `zero h0 X` is its only arrow to `X`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.TruthValues

open CategoryTheory Arche.Lessons.Category.Universal IsomorphismRules PullbackLaws SubobjectMeets
  TerminalObjects Classifiers Transposes

attribute [local instance] Monic.setoid

universe v u w

section General

variable {C : Type u} [Category.{v} C] {Z One Ω X Y : C} {tr : One ⟶ Ω}

/-- The only arrow `0_X` out of an initial object. -/
noncomputable def zero (h0 : Initial Z) (X : C) : Z ⟶ X := (h0 X).choose

theorem zero_only (h0 : Initial Z) (f : Z ⟶ X) : f = zero h0 X := (h0 X).choose_spec f

/-! ### cat.subobjects.least -/

/-- cat.subobjects.least.proof step 1, from (a) to (b). -/
theorem aToB (h0 : Initial Z) (one : Terminal One) (a : Mono (zero h0 One)) (X : C) :
    Mono (zero h0 X) := by
  have composite : zero h0 X ≫ bang one X = zero h0 One := zero_only h0 _
  exact ((CancelRules.monicRules (zero h0 X) (bang one X)).2.2) (composite ▸ a)

/-- cat.subobjects.least.proof step 2. It holds for every initial object. -/
theorem least (h0 : Initial Z) {R : C} (r : R ⟶ X) : zero h0 X = zero h0 R ≫ r := (zero_only h0 _).symm

/-- cat.subobjects.least.proof, the three clauses, with the remark on step 2 and the sentence on the
greatest and the least subobject. -/
theorem leastSubobject {C : Type u} [Category.{v} C] {Z One : C} (h0 : Initial Z) (one : Terminal One) :
    ((Mono (zero h0 One) ↔ ∀ X : C, Mono (zero h0 X)) ∧
      (Mono (zero h0 One) ↔ ∀ (Y : C) (f g : Y ⟶ Z), f = g)) ∧
    (∀ (X : C) (m : Mono (zero h0 X)) (r : Monic X), Monic.Le ⟨Z, zero h0 X, m⟩ r) ∧
    (CartesianClosed C → Mono (zero h0 One)) ∧
    (Terminal Z → Mono (zero h0 One)) ∧
    (∀ {R X : C} (r : R ⟶ X), zero h0 X = zero h0 R ≫ r) ∧
    ∀ {X : C} (r : Monic X), r.Le (Subobjects.whole X) := by
  have ac := monicIntoTerminal one (zero h0 One)
  refine ⟨⟨⟨aToB h0 one, fun b => b One⟩, ac⟩, fun X m r => ?_, fun closed => ?_, fun terminal => ?_,
    fun r => least h0 r, Subobjects.greatestSubobject⟩
  · exact ⟨zero h0 r.source, (least h0 r.arrow).symm⟩
  · -- Step 3.
    exact (InitialInClosed.strict closed h0 One).2 _
  · exact ac.mpr fun Y f g => sameInto terminal f g

/-- cat.subobjects.least, the paragraphs on sets and on rings. -/
theorem leastExamples :
    (∀ {Z X : Type u} (h0 : Initial Z), Function.Injective (zero h0 X) ∧ Set.range (zero h0 X) = ∅) ∧
    ∀ (h0 : Initial (RingCat.of ℤ)) (T : RingCat.{0}), (∀ x : T, x = 0) → ¬ Mono (zero h0 T) := by
  refine ⟨fun {Z X} h0 => ?_, fun _ T one => (notMonic T one).2 _⟩
  have empty := (initialSet Z).mp h0
  exact ⟨fun x => empty.elim x, Set.range_eq_empty _⟩

/-! ### cat.classifiers.false -/

/-- False, the characteristic arrow of `0 → 1`. -/
noncomputable def bot (h : Classifier tr) (h0 : Initial Z) (m : Mono (zero h0 One)) : One ⟶ Ω :=
  h.char (zero h0 One) m

/-- An arrow out of the terminal object is monic. -/
theorem pointMonic (h : Classifier tr) (p : One ⟶ X) : Mono p := (TerminalObjects.monic h.one).1 p

/-- Negation, the characteristic arrow of false. -/
noncomputable def neg (h : Classifier tr) (h0 : Initial Z) (m : Mono (zero h0 One)) : Ω ⟶ Ω :=
  h.char (bot h h0 m) (pointMonic h _)

/-- cat.classifiers.false. The two squares, the remark that false is monic, the cases in which `0 → 1`
is monic, and the independence of the initial object. -/
theorem falseDefinition {C : Type u} [Category.{v} C] {Z One Ω : C} {tr : One ⟶ Ω} (h : Classifier tr)
    (h0 : Initial Z) :
    (∀ m : Mono (zero h0 One), Pullback (bot h h0 m) tr (zero h0 One) (zero h0 One) ∧
      Mono (bot h h0 m) ∧ Pullback (neg h h0 m) tr (bot h h0 m) (𝟙 One)) ∧
    (CartesianClosed C → Mono (zero h0 One)) ∧ (Terminal Z → Mono (zero h0 One)) ∧
    ∀ {Z' : C} (h0' : Initial Z') (m : Mono (zero h0 One)) (m' : Mono (zero h0' One)),
      (⟨Z, zero h0 One, m⟩ : Monic One) ≈ ⟨Z', zero h0' One, m'⟩ ∧ bot h h0 m = bot h h0' m' := by
  have all := leastSubobject h0 h.one
  refine ⟨fun m => ⟨?_, pointMonic h _, ?_⟩, all.2.2.1, all.2.2.2.1, fun {Z'} h0' m m' => ?_⟩
  · have p := h.square (zero h0 One) m
    rwa [show bang h.one Z = zero h0 One from zero_only h0 _] at p
  · have p := h.square (bot h h0 m) (pointMonic h _)
    rwa [← bang_only h.one (𝟙 One)] at p
  · have same : (⟨Z, zero h0 One, m⟩ : Monic One) ≈ ⟨Z', zero h0' One, m'⟩ :=
      ⟨all.2.1 One m _, (leastSubobject h0' h.one).2.1 One m' _⟩
    exact ⟨same, (equivalence h _ _).mp same⟩

/-- cat.classifiers.false, the paragraph on sets. -/
theorem falseSets {Z : Type u} (h0 : Initial Z) (m : Mono (zero h0 (PUnit : Type u))) :
    bot (setClassifier true) h0 m = Classifiers.pick false ∧
    ∀ b, (neg (setClassifier true) h0 m ⟨b⟩).down = !b := by
  have empty := (initialSet Z).mp h0
  have no : bot (setClassifier true) h0 m = Classifiers.pick false := bits fun x => by
    have e := charAt true (zero h0 (PUnit : Type u)) m x
    exact Bool.eq_false_of_not_eq_true fun t => (e.mpr t).elim fun z _ => empty.false z
  refine ⟨no, fun b => ?_⟩
  have e := charAt true (bot (setClassifier true) h0 m) (pointMonic (setClassifier true) _) ⟨b⟩
  have image : (⟨b⟩ : ULift.{u} Bool) ∈ Set.range (bot (setClassifier true) h0 m) ↔ (!b) = true := by
    rw [no, Bool.not_eq_true']
    exact ⟨fun ⟨_, h⟩ => (congrArg ULift.down h).symm, fun h => ⟨.unit, ULift.ext h.symm⟩⟩
  exact Bool.eq_iff_iff.mpr (e.symm.trans image)

/-! ### cat.classifiers.true-and-false -/

/-- cat.classifiers.true-and-false.proof, all three clauses. The last conjunct is clause 3 with the
remark that `0 → 1` is monic there by itself. -/
theorem trueAndFalse {C : Type u} [Category.{v} C] {Z One Ω : C} {tr : One ⟶ Ω} (h : Classifier tr)
    (h0 : Initial Z) :
    (∀ m : Mono (zero h0 One),
      (bot h h0 m ≫ neg h h0 m = tr ∧ tr ≫ neg h h0 m = bot h h0 m) ∧
      (bot h h0 m = tr ↔ Nonempty (One ⟶ Z)) ∧
      (Nonempty (One ⟶ Z) ↔ IsIso (zero h0 One))) ∧
    (CartesianClosed C → ¬ InitialInClosed.Degenerate C →
      ∃ m : Mono (zero h0 One), bot h h0 m ≠ tr) := by
  have two (m : Mono (zero h0 One)) : bot h h0 m = tr ↔ Nonempty (One ⟶ Z) := by
    -- Step 3. The test with the identity of 1.
    have test := h.members (zero h0 One) m One (𝟙 One)
    have left : 𝟙 One ≫ h.char (zero h0 One) m = everywhere h.one tr One ↔ bot h h0 m = tr := by
      rw [Category.id_comp, everywhere, ← bang_only h.one (𝟙 One), Category.id_comp, bot]
    rw [← left, test]
    exact ⟨fun ⟨f, _⟩ => ⟨f⟩, fun ⟨f⟩ => ⟨f, sameInto h.one _ _⟩⟩
  refine ⟨fun m => ⟨⟨?_, ?_⟩, two m, ?_⟩, fun closed not => ?_⟩
  · -- Step 1. The square that defines negation commutes.
    have e := (h.square (bot h h0 m) (pointMonic h _)).comm
    rwa [← bang_only h.one (𝟙 One), Category.id_comp] at e
  · -- Step 2. Exchange the two sides of the square that defines false, and pull back.
    have p := ((falseDefinition h h0).1 m).1.swap
    obtain ⟨m', e⟩ := pulling h tr (pointMonic h (bot h h0 m)) p
    exact e.symm
  · constructor
    · rintro ⟨f⟩
      exact (isIso_iff _).mpr ⟨f, sameFrom h0 _ _, sameInto h.one _ _⟩
    · intro iso
      obtain ⟨g, _⟩ := (isIso_iff _).mp iso
      exact ⟨g⟩
  · -- Step 4.
    have m := (leastSubobject h0 h.one).2.2.1 closed
    exact ⟨m, fun same => not (((InitialInClosed.collapse closed h0 h.one).2.2.1).mp ((two m).mp same))⟩

end General

/-! ### Categories of functions -/

section Functions

open FunctionCategories SubobjectMeets

variable {C : Type u} [Category.{v} C]

/-- If each element is the value of exactly one arrow at a fixed `t`, a monic arrow is injective. -/
theorem injectiveByElements (F : Functions.{u, v, w} C) {E : C} (t : F.carrier E)
    (element : ∀ (A : C) (x : F.carrier A), ∃ a : E ⟶ A, F.fn a t = x ∧ ∀ b : E ⟶ A, F.fn b t = x → b = a)
    {A B : C} (f : A ⟶ B) (mono : Mono f) : Function.Injective (F.fn f) := by
  intro x y same
  obtain ⟨a, ha, _⟩ := element A x
  obtain ⟨b, hb, _⟩ := element A y
  have agree : a ≫ f = b ≫ f := by
    obtain ⟨c, _, only⟩ := element B (F.fn f x)
    exact (only _ (by rw [F.comp, ha])).trans (only _ (by rw [F.comp, hb, same])).symm
  have equal : a = b := mono.right_cancellation a b agree
  rw [← ha, equal, hb]

/-- In a category of functions with such a `t`, the monic arrows are the injective ones. -/
theorem monicByElements (F : Functions.{u, v, w} C) {E : C} (t : F.carrier E)
    (element : ∀ (A : C) (x : F.carrier A), ∃ a : E ⟶ A, F.fn a t = x ∧ ∀ b : E ⟶ A, F.fn b t = x → b = a)
    {A B : C} (f : A ⟶ B) : Mono f ↔ Function.Injective (F.fn f) :=
  ⟨injectiveByElements F t element f, monicOfInjective F f⟩

/-- A triangle commutes when it commutes on elements. -/
theorem readComposite (F : Functions.{u, v, w} C) {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) :
    f ≫ g = k ↔ ∀ x, F.fn g (F.fn f x) = F.fn k x :=
  ⟨fun e x => by rw [← F.comp, e], fun e => F.ext _ _ fun x => (F.comp f g x).trans (e x)⟩

/-- A function whose values lie in the image of an injective function factors through it. -/
theorem factor {S X T : Type*} (s : S → X) (a : T → X) (h : ∀ t, a t ∈ Set.range s) :
    ∃ f : T → S, ∀ t, s (f t) = a t := ⟨fun t => (h t).choose, fun t => (h t).choose_spec⟩

/-- An arrow factors through `s` when its values lie in the image of `s`, if every function whose
composite with `s` is an arrow is itself an arrow. -/
theorem belowByValues (F : Functions.{u, v, w} C) {S X T : C} (s : S ⟶ X) (a : T ⟶ X)
    (lift : ∀ f : F.carrier T → F.carrier S, (∀ t, F.fn s (f t) = F.fn a t) → ∃ g : T ⟶ S, F.fn g = f) :
    Below a s ↔ ∀ t, F.fn a t ∈ Set.range (F.fn s) := by
  constructor
  · rintro ⟨f, rfl⟩ t
    exact ⟨F.fn f t, (F.comp f s t).symm⟩
  · intro h
    obtain ⟨f, hf⟩ := factor (F.fn s) (F.fn a) h
    obtain ⟨g, rfl⟩ := lift f hf
    exact ⟨g, F.ext _ _ fun t => (F.comp g s t).trans (hf t)⟩

end Functions

/-! ### Sets with two marked elements -/

open ConcreteCategories FunctionCategories

/-- A set with two marked elements, which may be equal. -/
structure TwoMarked : Type (u + 1) where
  carrier : Type u
  p : carrier
  q : carrier

theorem twoMarked : IsConcrete (fun A : TwoMarked.{u} => A.carrier) (fun A B f => f A.p = B.p ∧ f A.q = B.q) where
  one _ := ⟨rfl, rfl⟩
  comp _ _ _ _ g hf hg := ⟨(congrArg g hf.1).trans hg.1, (congrArg g hf.2).trans hg.2⟩

instance : Category.{u} TwoMarked.{u} := (cat twoMarked).toCategory

namespace TwoMarked

/-- A function that respects the marked elements. -/
def arrow {A B : TwoMarked.{u}} (f : A.carrier → B.carrier) (hp : f A.p = B.p) (hq : f A.q = B.q) : A ⟶ B :=
  (⟨f, hp, hq⟩ : Arrow (U := fun A : TwoMarked.{u} => A.carrier) (fun A B f => f A.p = B.p ∧ f A.q = B.q) A B)

/-- The function of an arrow. -/
def fn {A B : TwoMarked.{u}} (f : A ⟶ B) : A.carrier → B.carrier := Arrow.fn f

theorem marks {A B : TwoMarked.{u}} (f : A ⟶ B) : fn f A.p = B.p ∧ fn f A.q = B.q := Arrow.adm f

theorem eq {A B : TwoMarked.{u}} {f g : A ⟶ B} (h : ∀ x, fn f x = fn g x) : f = g := Arrow.eq h

/-- The underlying functions. -/
@[reducible] def functions : Functions.{u + 1, u, u} TwoMarked.{u} where
  carrier A := A.carrier
  fn := fn
  ext _ _ h := eq h
  one _ _ := rfl
  comp _ _ _ := rfl

theorem read {A B D : TwoMarked.{u}} (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) :
    f ≫ g = k ↔ ∀ x, fn g (fn f x) = fn k x := readComposite functions f g k

/-- The object 1 of step 1. -/
def one : TwoMarked.{u} := ⟨PUnit, .unit, .unit⟩

/-- The object 0 of step 1, with `false` for 0 and `true` for 1. -/
def start : TwoMarked.{u} := ⟨ULift Bool, ⟨false⟩, ⟨true⟩⟩

/-- cat.classifiers.false-always.witness step 1. -/
theorem terminal : Terminal one.{u} := fun _ => ⟨arrow (fun _ => .unit) rfl rfl, fun _ => eq fun _ => rfl⟩

/-- cat.classifiers.false-always.witness step 1. -/
theorem initial : Initial start.{u} := by
  intro A
  refine ⟨arrow (fun b => if b.down then A.q else A.p) rfl rfl, fun g => eq ?_⟩
  rintro ⟨_ | _⟩
  · exact (marks g).1
  · exact (marks g).2

/-- The object `F`. Its further element is `none`. -/
def free : TwoMarked.{u} := ⟨Option (ULift Bool), some ⟨false⟩, some ⟨true⟩⟩

/-- The arrow that belongs to the element `x`. -/
def hat {A : TwoMarked.{u}} (x : A.carrier) : free ⟶ A :=
  arrow (fun z => z.elim x fun b => if b.down then A.q else A.p) rfl rfl

/-- cat.classifiers.false-always.witness step 2. -/
theorem hat_only {A : TwoMarked.{u}} (x : A.carrier) :
    fn (hat x) none = x ∧ ∀ b : free ⟶ A, fn b none = x → b = hat x := by
  refine ⟨rfl, fun b hb => eq ?_⟩
  rintro (_ | ⟨_ | _⟩)
  · exact hb
  · exact (marks b).1
  · exact (marks b).2

/-- cat.classifiers.false-always.witness step 2. -/
theorem monic_iff {A B : TwoMarked.{u}} (f : A ⟶ B) : Mono f ↔ Function.Injective (fn f) :=
  monicByElements functions (E := free) none (fun _ x => ⟨hat x, hat_only x⟩) f

/-- cat.classifiers.false-always.witness step 3. -/
theorem pullbacks : TradingLimits.HasPullbacks TwoMarked.{u} := by
  intro X Y W f g
  let E : TwoMarked.{u} := ⟨Pairs (fn f) (fn g), ⟨(X.p, Y.p), (marks f).1.trans (marks g).1.symm⟩,
    ⟨(X.q, Y.q), (marks f).2.trans (marks g).2.symm⟩⟩
  refine ⟨E, arrow (fun z => z.1.1) rfl rfl, arrow (fun z => z.1.2) rfl rfl, eq fun z => z.2, fun T a b h => ?_⟩
  have match' := (read a f (b ≫ g)).mp h
  refine ⟨arrow (fun z => ⟨(fn a z, fn b z), match' z⟩) (Subtype.ext (Prod.ext (marks a).1 (marks b).1))
    (Subtype.ext (Prod.ext (marks a).2 (marks b).2)), ⟨eq fun _ => rfl, eq fun _ => rfl⟩, fun m hm => eq fun z => ?_⟩
  exact Subtype.ext (Prod.ext ((read _ _ _).mp hm.1 z) ((read _ _ _).mp hm.2 z))

/-- The object `Ω` of step 4, with both marks at yes. -/
def truth : TwoMarked.{u} := ⟨ULift Bool, ⟨true⟩, ⟨true⟩⟩

/-- The arrow that selects yes. -/
def yes : one.{u} ⟶ truth := arrow (fun _ => ⟨true⟩) rfl rfl

theorem everywhere_value (T : TwoMarked.{u}) (t : T.carrier) :
    fn (everywhere terminal yes T) t = ⟨true⟩ := rfl

open Classical in
/-- The characteristic function of step 4. -/
noncomputable def mark {S X : TwoMarked.{u}} (s : S ⟶ X) : X ⟶ truth :=
  arrow (fun x => ⟨decide (x ∈ Set.range (fn s))⟩)
    (ULift.ext (decide_eq_true ⟨S.p, (marks s).1⟩)) (ULift.ext (decide_eq_true ⟨S.q, (marks s).2⟩))

open Classical in
theorem mark_yes {S X : TwoMarked.{u}} (s : S ⟶ X) (x : X.carrier) :
    fn (mark s) x = ⟨true⟩ ↔ x ∈ Set.range (fn s) :=
  ⟨fun e => of_decide_eq_true (congrArg ULift.down e), fun h => ULift.ext (decide_eq_true h)⟩

/-- cat.classifiers.false-always.witness step 4, the factor respects the marks. -/
theorem below_iff {S X T : TwoMarked.{u}} (s : S ⟶ X) (inj : Function.Injective (fn s)) (a : T ⟶ X) :
    Below a s ↔ ∀ t, fn a t ∈ Set.range (fn s) := by
  refine belowByValues functions s a fun f hf => ⟨arrow f (inj ?_) (inj ?_), rfl⟩
  · exact (hf _).trans ((marks a).1.trans (marks s).1.symm)
  · exact (hf _).trans ((marks a).2.trans (marks s).2.symm)

theorem membership {S X : TwoMarked.{u}} (s : S ⟶ X) (hs : Mono s) : Membership terminal yes s (mark s) := by
  intro T a
  rw [read, below_iff s ((monic_iff s).mp hs)]
  exact forall_congr' fun t => mark_yes s (fn a t)

/-- cat.classifiers.false-always.witness step 4. -/
theorem classifier : Classifier yes.{u} := by
  refine ⟨terminal, fun {S X} s hs => ⟨mark s, square _ (fork _ hs (membership s hs)), fun χ p => eq fun x => ?_⟩⟩
  -- The test with the arrow of an element.
  have test := members terminal p free (hat x)
  rw [read, below_iff s ((monic_iff s).mp hs)] at test
  have left : (∀ t, fn χ (fn (hat x) t) = fn (everywhere terminal yes free) t) ↔ fn χ x = ⟨true⟩ := by
    refine ⟨fun h => h none, fun h => ?_⟩
    rintro (_ | ⟨_ | _⟩)
    · exact h
    · exact (marks χ).1
    · exact (marks χ).2
  have right : (∀ t, fn (hat x) t ∈ Set.range (fn s)) ↔ x ∈ Set.range (fn s) := by
    refine ⟨fun h => h none, fun h => ?_⟩
    rintro (_ | ⟨_ | _⟩)
    · exact h
    · exact ⟨S.p, (marks s).1⟩
    · exact ⟨S.q, (marks s).2⟩
  rw [left, right] at test
  exact ULift.ext (Bool.eq_iff_iff.mpr (((ULift.ext_iff).symm.trans (test.trans (mark_yes s x).symm)).trans ULift.ext_iff))

/-- The remark that the category is the coslice under a set with two elements. An object is a function
out of `{0, 1}`, and a function respects the marks exactly when it makes the triangle commute. -/
theorem coslice : (∀ X : Type u, Function.Bijective fun (r : ULift.{u} Bool ⟶ X) => (r ⟨false⟩, r ⟨true⟩)) ∧
    ∀ {X X' : Type u} (r : ULift.{u} Bool ⟶ X) (r' : ULift.{u} Bool ⟶ X') (f : X ⟶ X'),
      r ≫ f = r' ↔ f (r ⟨false⟩) = r' ⟨false⟩ ∧ f (r ⟨true⟩) = r' ⟨true⟩ := by
  have ext {X : Type u} (r r' : ULift.{u} Bool ⟶ X) (h : r ⟨false⟩ = r' ⟨false⟩) (h' : r ⟨true⟩ = r' ⟨true⟩) :
      r = r' := by
    refine ConcreteCategory.hom_ext r r' ?_
    rintro ⟨_ | _⟩
    · exact h
    · exact h'
  refine ⟨fun X => ⟨fun r r' h => ext r r' (congrArg Prod.fst h) (congrArg Prod.snd h), fun z =>
    ⟨↾fun b => if b.down then z.2 else z.1, rfl⟩⟩, fun r r' f => ⟨?_, fun h => ext _ _ h.1 h.2⟩⟩
  rintro rfl
  exact ⟨rfl, rfl⟩

end TwoMarked

open TwoMarked in
/-- cat.classifiers.false-always.witness, steps 1 to 5 and the last remark. -/
theorem falseAlways :
    (Initial start.{u} ∧ Terminal one.{u} ∧ TradingLimits.HasPullbacks TwoMarked.{u} ∧ Classifier yes.{u}) ∧
    (∀ {A B : TwoMarked.{u}} (f : A ⟶ B), Mono f ↔ Function.Injective (fn f)) ∧
    (∀ f : start.{u} ⟶ one, ¬ Mono f) ∧ ¬ CartesianClosed TwoMarked.{u} := by
  -- Step 5.
  have glued (f : start.{u} ⟶ one) : ¬ Mono f := fun mono =>
    Bool.noConfusion (congrArg ULift.down ((monic_iff f).mp mono (a₁ := ⟨false⟩) (a₂ := ⟨true⟩) rfl))
  exact ⟨⟨initial, terminal, pullbacks, classifier⟩, monic_iff, glued, fun closed =>
    glued _ ((InitialInClosed.strict closed initial one).2 (zero initial one))⟩

/-- cat.classifiers.false-always is refuted, in every universe. -/
theorem falseAlwaysRefuted :
    ¬ ∀ (C : Type (u + 1)) [Category.{u} C] (Z One : C), Initial Z → Terminal One →
      TradingLimits.HasPullbacks C → HasClassifier C → ∀ f : Z ⟶ One, Mono f := by
  intro claim
  obtain ⟨⟨i, t, p, c⟩, _, no, _⟩ := falseAlways.{u}
  exact no _ (claim TwoMarked.{u} _ _ i t p ⟨_, _, _, c⟩ (zero i _))

end Arche.Lessons.Category.TruthValues

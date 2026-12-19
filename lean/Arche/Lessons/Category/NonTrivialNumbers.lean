import Arche.Lessons.Category.ClassifierExamples
import Arche.Lessons.Category.Cocomplete
import Arche.Lessons.Category.PeanoNumbers
import Arche.Lessons.Category.TruthValues

/-!
Certificates for false, negation and the natural numbers, and for the question which assumptions the
theorems use (issue 525). In Lean, `f ≫ g` is the prose `g ∘ f`. False and negation are `TruthValues.bot`
and `TruthValues.neg`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.NonTrivialNumbers

open CategoryTheory Arche.Lessons.Category.Universal IsomorphismRules TerminalObjects PointsAndProbes
  NumbersObjects InfiniteNumbers Classifiers TruthValues Transposes InitialInClosed

universe v u w t

section General

variable {C : Type u} [Category.{v} C] {Z One Ω N : C} {tr : One ⟶ Ω} {z : One ⟶ N} {s : N ⟶ N}

/-- cat.numbers.not-trivial, what is asked of the classifier: an object with two different points and an
arrow that sends the first to the second. -/
theorem twoFacts (h : Naturals z s) {false' true' : One ⟶ Ω} {not' : Ω ⟶ Ω} (value : false' ≫ not' = true')
    (differ : false' ≠ true') : z ≫ s ≠ z := by
  -- Step 1. The sequence.
  obtain ⟨u, ⟨start, step⟩, _⟩ := h Ω false' not'
  -- Step 2. The first two values.
  have second : (z ≫ s) ≫ u = true' := by
    rw [Category.assoc, step, ← Category.assoc, start, value]
  intro same
  apply differ
  rw [← start, ← second, same]

/-- Step 3. An arrow from 1 to 0 leaves every object at most one point. -/
theorem onePointOfArrow (h0 : Initial Z) (one : Terminal One) (e : One ⟶ Z) : OnePoint One := by
  intro X x y
  have through (x : One ⟶ X) : x = e ≫ TruthValues.zero h0 One ≫ x := by
    rw [← Category.assoc, sameInto one (e ≫ TruthValues.zero h0 One) (𝟙 One), Category.id_comp]
  rw [through x, through y, sameFrom h0 (TruthValues.zero h0 One ≫ x) (TruthValues.zero h0 One ≫ y)]

/-- cat.numbers.not-trivial.proof. -/
theorem notTrivial {C : Type u} [Category.{v} C] {Z One Ω N : C} {tr : One ⟶ Ω} {z : One ⟶ N} {s : N ⟶ N}
    (k : Classifier tr) (h0 : Initial Z) (h : Naturals z s) :
    -- 1.
    (∀ m : Mono (TruthValues.zero h0 One), (NonTrivial z s ↔ bot k h0 m ≠ tr) ∧
      (NonTrivial z s ↔ ¬ Nonempty (One ⟶ Z))) ∧
    -- 2.
    (CartesianClosed C → ¬ Degenerate C → Mono (TruthValues.zero h0 One) ∧ NonTrivial z s) := by
  have facts := trueAndFalse k h0
  have first (m : Mono (TruthValues.zero h0 One)) (ne : bot k h0 m ≠ tr) : NonTrivial z s :=
    twoFacts h (facts.1 m).1.1 ne
  have converse (move : NonTrivial z s) : ¬ Nonempty (One ⟶ Z) := fun ⟨e⟩ =>
    move ((((trivialNumbers k.one).2.1 h).1).mpr (onePointOfArrow h0 k.one e))
  refine ⟨fun m => ?_, fun closed not => ?_⟩
  · have two := (facts.1 m).2.1
    exact ⟨⟨fun move same => converse move (two.mp same), first m⟩,
      converse, fun none => first m fun same => none (two.mp same)⟩
  · -- Step 4.
    obtain ⟨m, ne⟩ := facts.2 closed not
    exact ⟨m, first m ne⟩

/-- cat.numbers.not-trivial, clause 2 in a category that need not have an initial object. -/
theorem withoutInitial (k : Classifier tr) (h : Naturals z s) (closed : CartesianClosed C)
    (not : ¬ Degenerate C) : NonTrivial z s := by
  intro same
  apply not
  have few := collapse k.one h same
  -- The arrows `X ⟶ Y` match the points of the exponential, so there is at most one.
  have thin {X Y : C} (f g : X ⟶ Y) : f = g := by
    obtain ⟨_, _, powers⟩ := CartesianClosedLaws.closed_iff.mp closed
    obtain ⟨E, Q, q₁, q₂, ev, hE⟩ := powers X Y
    have hP : Product (bang k.one X) (𝟙 X) := fun S a b =>
      ⟨b, ⟨sameInto k.one _ _, Category.comp_id b⟩, fun y hy => (Category.comp_id y).symm.trans hy.2⟩
    obtain ⟨a, ha, _⟩ := hE.transpose _ _ hP f
    obtain ⟨b, hb, _⟩ := hE.transpose _ _ hP g
    obtain rfl := few E a b
    obtain ⟨m, ⟨m₁, m₂⟩, _⟩ := hE.product X (bang k.one X ≫ a) (𝟙 X)
    exact (ha m m₁ m₂).symm.trans (hb m m₁ m₂)
  -- `X ⟶ 1` is monic, and its characteristic arrow is true.
  have back (X : C) : Nonempty (One ⟶ X) := by
    have mono : Mono (bang k.one X) := ⟨fun _ _ _ => thin _ _⟩
    obtain ⟨f, _⟩ := (k.members _ mono _ (𝟙 One)).mp (few _ _ _)
    exact ⟨f⟩
  refine ⟨⟨One⟩, fun X Y => ?_⟩
  obtain ⟨f⟩ := back Y
  exact ⟨bang k.one X ≫ f, fun _ => thin _ _⟩

/-- The paragraphs of cat.numbers.infinite and cat.numbers.peano on the setting of the book. -/
theorem bookSetting (closed : CartesianClosed C) (not : ¬ Degenerate C) (k : Classifier tr)
    (h0 : Initial Z) (h : Naturals z s) :
    NonTrivial z s ∧ (∃ (P : C) (p₁ p₂ : P ⟶ N), Product p₁ p₂) ∧
    (¬ ∃ x : One ⟶ N, x ≫ s = z) ∧ ((∀ m n, m ≠ n → place z s m ≠ place z s n) ∧ PointInfinite One N) ∧
    (PointInjective One s ∧ ¬ PointSurjective One s ∧ DedekindInfinite One N) ∧ Mono s := by
  have move := ((notTrivial k h0 h).2 closed not).2
  obtain ⟨P, p₁, p₂, hP⟩ := (CartesianClosedLaws.closed_iff.mp closed).2.1 N N
  obtain ⟨_, missed, all, dedekind⟩ := infinite k.one h move
  exact ⟨move, ⟨P, p₁, p₂, hP⟩, missed, all, dedekind hP, ((PeanoNumbers.peano h).2.2.2.1 hP).1⟩

end General

/-! ### The order D < S -/

section Order

/-- Implication in the order, the greatest `x` with `x ∧ b ≤ k`. -/
theorem implication : ∀ b k : Bool, IsGreatest {x | x ⊓ b ≤ k} (!b || k) := by
  intro b k
  constructor
  · cases b <;> cases k <;> decide
  · intro x hx
    revert hx
    cases b <;> cases k <;> cases x <;> decide

theorem orderProduct (x y : Bool) : Product (homOfLE (inf_le_left : x ⊓ y ≤ x)) (homOfLE inf_le_right) :=
  fun _ a b => ⟨homOfLE (le_inf (leOfHom a) (leOfHom b)), ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun _ _ => Subsingleton.elim _ _⟩

/-- All exponentials. -/
theorem orderClosed : CartesianClosed Bool := by
  refine CartesianClosedLaws.closed_iff.mpr ⟨⟨true, (terminal_iff true).mpr Bool.le_true⟩,
    fun x y => ⟨_, _, _, orderProduct x y⟩, fun b k => ?_⟩
  refine ⟨(!b || k), (!b || k) ⊓ b, homOfLE inf_le_left, homOfLE inf_le_right, homOfLE (implication b k).1,
    orderProduct _ _, fun {A P} p₁ p₂ hP f => ?_⟩
  obtain ⟨m, _⟩ := hP (A ⊓ b) (homOfLE inf_le_left) (homOfLE inf_le_right)
  have le : A ⊓ b ≤ k := (leOfHom m).trans (leOfHom f)
  exact ⟨homOfLE ((implication b k).2 le), fun _ _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- cat.numbers.not-trivial, the paragraph on the classifier, and x.cat.numbers.assumptions.solution, part (b).
`false` is D and `true` is S. -/
theorem orderExample :
    FiniteLimits.FinitelyComplete.{0, 0, w, t} Bool ∧ Cocomplete.FinitelyCocomplete.{0, 0, w, t} Bool ∧
    Initial false ∧ Terminal true ∧ CartesianClosed Bool ∧ ¬ Degenerate Bool ∧
    (∀ (X Y : Bool) (f g : X ⟶ Y), f = g) ∧ Naturals (𝟙 true) (𝟙 true) ∧ ¬ NonTrivial (𝟙 true) (𝟙 true) ∧
    ¬ HasClassifier Bool := by
  have top : Terminal true := (terminal_iff true).mpr Bool.le_true
  have bottom : Initial false := (initial_iff false).mpr Bool.false_le
  have equal {X Y Q : Bool} (f g : X ⟶ Y) (q : Q ⟶ X) (e : Nonempty (X ⟶ Q)) : Equaliser q f g :=
    ⟨Subsingleton.elim _ _, fun _ k _ => ⟨k ≫ e.some, Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩⟩
  have nno : Naturals (𝟙 true) (𝟙 true) := (oneNaturals top).mpr fun _ _ _ => Subsingleton.elim _ _
  have not : ¬ Degenerate Bool := fun h => by
    obtain ⟨f, _⟩ := h.2 true false
    exact absurd (leOfHom f) (by decide)
  have trivial' : ¬ NonTrivial (𝟙 true) (𝟙 true) := fun h => h (Category.comp_id _)
  refine ⟨(FiniteLimits.finiteLimits Bool).1.mpr ⟨⟨_, top⟩, fun x y => ⟨_, _, _, orderProduct x y⟩,
      fun X Y f g => ⟨X, 𝟙 X, equal f g _ ⟨𝟙 X⟩⟩⟩,
    (Cocomplete.fewColimits.{0, 0, w, t, 0}).2.1.mpr ⟨⟨_, bottom⟩, fun x y => ⟨x ⊔ y, homOfLE le_sup_left,
      homOfLE le_sup_right, fun S a b => ⟨homOfLE (sup_le (leOfHom a) (leOfHom b)),
        ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩⟩,
      fun X Y f g => ⟨Y, 𝟙 Y, Subsingleton.elim _ _, fun _ k _ => ⟨k, Subsingleton.elim _ _,
        fun _ _ => Subsingleton.elim _ _⟩⟩⟩,
    bottom, top, orderClosed, not, fun _ _ _ _ => Subsingleton.elim _ _, nno, trivial', ?_⟩
  -- With a classifier the theorem would apply.
  rintro ⟨One, Ω, tr, k⟩
  have e : One = true := by
    cases One
    · exact absurd (leOfHom (k.one true).choose) (by decide)
    · rfl
  subst e
  exact trivial' ((notTrivial k bottom nno).2 orderClosed not).2

/-- x.cat.numbers.assumptions.solution, parts (b) and (c). -/
theorem assumptions :
    (FiniteLimits.FinitelyComplete.{0, 0, w, t} Bool ∧ CartesianClosed Bool ∧ Initial false ∧
      ¬ Degenerate Bool ∧ Terminal true ∧ Naturals (𝟙 true) (𝟙 true) ∧ 𝟙 true ≫ 𝟙 true = 𝟙 true) ∧
    Terminal Ob.one ∧ Naturals InfiniteNumbers.zero succ ∧ InfiniteNumbers.zero ≫ succ ≠ InfiniteNumbers.zero ∧
      ¬ ∃ p : Ob.num ⟶ Ob.num, InfiniteNumbers.zero ≫ p = InfiniteNumbers.zero ∧ succ ≫ p = 𝟙 Ob.num := by
  have order := orderExample.{w, t}
  exact ⟨⟨order.1, order.2.2.2.2.1, order.2.2.1, order.2.2.2.2.2.1, order.2.2.2.1, order.2.2.2.2.2.2.2.1,
    Category.comp_id _⟩, oneIsTerminal, zero_succ, withoutProduct.2.2.1, fun ⟨p, _, hp⟩ => noPredecessor ⟨p, hp⟩⟩

end Order

/-! ### The other two assumptions of clause 2 -/

section Needed

open ClassifierExamples

/-- cat.numbers.not-trivial, the paragraph on the exponentials. Pointed sets have all pullbacks, `0 → 1`
is an isomorphism, and false is true. -/
theorem pointedExample :
    Initial PointedSets.one.{u} ∧ IsIso (TruthValues.zero PointedSets.null.{u}.1 PointedSets.one) ∧
    Classifier PointedSets.yes.{u} ∧ TradingLimits.HasPullbacks Pointed.{u} ∧
    ¬ Degenerate Pointed.{u} ∧ ¬ CartesianClosed Pointed.{u} ∧
    (∀ X : Pointed.{u}, ∃! _x : PointedSets.one ⟶ X, True) ∧
    Naturals (𝟙 PointedSets.one.{u}) (𝟙 _) ∧ ¬ NonTrivial (𝟙 PointedSets.one.{u}) (𝟙 _) :=
  ⟨PointedSets.null.1,
    (isIso_iff _).mpr ⟨𝟙 _, sameFrom PointedSets.null.1 _ _, sameFrom PointedSets.null.1 _ _⟩,
    PointedSets.classifier, ClassifierExamples.pointed.{u}.2.1, ClassifierExamples.pointed.{u}.2.2.2.1.2.2,
    ClassifierExamples.pointed.{u}.2.2.2.2.1, (nullPoints PointedSets.null).1,
    (nullPoints PointedSets.null).2, fun h => h (Category.comp_id _)⟩

/-- cat.numbers.not-trivial, the sentence on the category with one object and one arrow. -/
theorem oneArrow {C : Type u} [Category.{v} C] (c : C) (object : ∀ X : C, X = c) (arrow : ∀ f : c ⟶ c, f = 𝟙 c) :
    Degenerate C ∧ Initial c ∧ CartesianClosed C ∧ Classifier (𝟙 c) ∧ Naturals (𝟙 c) (𝟙 c) ∧
      ∀ {N : C} {z : c ⟶ N} {s : N ⟶ N}, Naturals z s → ¬ NonTrivial z s := by
  have single : Degenerate C := InitialInClosed.degenerate.2.2.1 c object arrow
  have same {X Y : C} (f g : X ⟶ Y) : f = g := by
    obtain ⟨_, only⟩ := single.2 X Y
    exact (only f).trans (only g).symm
  have top : Terminal c := fun X => single.2 X c
  refine ⟨single, single.2 c, CartesianClosedLaws.degenerateClosed single.1 single.2, ⟨top, fun {S X} s _ => ?_⟩,
    (oneNaturals top).mpr fun _ _ _ => same _ _, fun _ move => move (same _ _)⟩
  obtain ⟨χ, only⟩ := single.2 X c
  exact ⟨χ, ⟨same _ _, fun {T} _ _ _ => ⟨(single.2 T S).choose, ⟨same _ _, same _ _⟩, fun _ _ => same _ _⟩⟩, fun χ' _ => only χ'⟩

/-- There is such a category. -/
theorem oneArrowExample : ∃ c : Discrete PUnit.{u + 1}, (∀ X, X = c) ∧ ∀ f : c ⟶ c, f = 𝟙 c :=
  ⟨⟨.unit⟩, fun _ => rfl, fun _ => Subsingleton.elim _ _⟩

end Needed

end Arche.Lessons.Category.NonTrivialNumbers

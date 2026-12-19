import Arche.Lessons.Category.TerminalObjects
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
Certificates for points, separators and generalised elements (issue 493). In Lean, `f ≫ g` is the
prose `g ∘ f`, so `x ≫ f` is the image of the point `x` under `f`. `SeparatingTerminal.Separator` is
the definition of a separator. Mathlib's `IsSeparator` is not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.PointsAndProbes

open CategoryTheory Arche.Lessons.Category.Universal IsomorphismRules SeparatingTerminal
  TerminalObjects

universe v u w

section General

variable {C : Type u} [Category.{v} C] {X Y : C}

/-- cat.points.point-maps. Different points have different images. -/
def PointInjective (T : C) (f : X ⟶ Y) : Prop := ∀ x₁ x₂ : T ⟶ X, x₁ ≫ f = x₂ ≫ f → x₁ = x₂

/-- cat.points.point-maps. Every point is reached. -/
def PointSurjective (T : C) (f : X ⟶ Y) : Prop := ∀ y : T ⟶ Y, ∃ x : T ⟶ X, x ≫ f = y

/-- cat.receipts.separator. A terminal object that is a separator. -/
def WellPointed (C : Type u) [Category.{v} C] : Prop := ∃ T : C, Universal.Terminal T ∧ Separator T

/-- cat.points.all-probes.proof. -/
theorem allProbes (f g : X ⟶ Y) :
    (f = g → ∀ (S : C) (s : S ⟶ X), s ≫ f = s ≫ g) ∧
    ((∀ (S : C) (s : S ⟶ X), s ≫ f = s ≫ g) → 𝟙 X ≫ f = 𝟙 X ≫ g) ∧
    (𝟙 X ≫ f = 𝟙 X ≫ g → f = g) ∧
    (∀ S : C, Separator S ↔
      ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), (∀ s : S ⟶ X, s ≫ f = s ≫ g) → f = g) := by
  refine ⟨fun h S s => by rw [h], fun h => h X (𝟙 X), fun h => ?_,
    fun S => ⟨equal S, separate S⟩⟩
  calc
    f = 𝟙 X ≫ f := (Category.id_comp f).symm
    _ = 𝟙 X ≫ g := h
    _ = g := Category.id_comp g

/-- cat.points.compare.proof, step 1. The rule `x ↦ x ∘ j` has a named inverse and respects `f`. -/
theorem changeTerminal {T T' : C} (h : Universal.Terminal T) (h' : Universal.Terminal T')
    (j : T' ⟶ T) :
    ∃ j' : T ⟶ T', Inverse j j' ∧
      (∀ X : C, Function.LeftInverse (fun x' : T' ⟶ X => j' ≫ x') (fun x : T ⟶ X => j ≫ x) ∧
        Function.RightInverse (fun x' : T' ⟶ X => j' ≫ x') (fun x : T ⟶ X => j ≫ x)) ∧
      ∀ {X Y : C} (f : X ⟶ Y), (∀ x : T ⟶ X, (j ≫ x) ≫ f = j ≫ (x ≫ f)) ∧
        (PointInjective T f ↔ PointInjective T' f) ∧
        (PointSurjective T f ↔ PointSurjective T' f) := by
  obtain ⟨j', _⟩ := h' T
  have iso : Inverse j j' := ⟨sameInto h' _ _, sameInto h _ _⟩
  have there (X : C) (x : T ⟶ X) : j' ≫ (j ≫ x) = x := (homBijections j j' iso X).2.2 x
  have back (X : C) (x' : T' ⟶ X) : j ≫ (j' ≫ x') = x' := (homBijections j j' iso X).2.1 x'
  refine ⟨j', iso, fun X => ⟨there X, back X⟩, fun {X Y} f => ⟨fun x => Category.assoc _ _ _,
    ⟨fun inj x₁ x₂ same => ?_, fun inj x₁ x₂ same => ?_⟩,
    ⟨fun onto y => ?_, fun onto y => ?_⟩⟩⟩
  · have images : (j' ≫ x₁) ≫ f = (j' ≫ x₂) ≫ f := by rw [Category.assoc, same, Category.assoc]
    rw [← back X x₁, inj _ _ images, back]
  · have images : (j ≫ x₁) ≫ f = (j ≫ x₂) ≫ f := by rw [Category.assoc, same, Category.assoc]
    rw [← there X x₁, inj _ _ images, there]
  · obtain ⟨x, hx⟩ := onto (j' ≫ y)
    exact ⟨j ≫ x, by rw [Category.assoc, hx, back]⟩
  · obtain ⟨x, hx⟩ := onto (j ≫ y)
    exact ⟨j' ≫ x, by rw [Category.assoc, hx, there]⟩

/-- cat.points.compare.proof, step 2. -/
theorem monicPoints (T : C) (f : X ⟶ Y) (mono : Mono f) : PointInjective T f :=
  fun x₁ x₂ same => mono.right_cancellation x₁ x₂ same

/-- cat.points.compare.proof, step 3. -/
theorem injectiveMonic {T : C} (separates : Separator T) (f : X ⟶ Y) (inj : PointInjective T f) :
    Mono f := by
  constructor
  intro S g h same
  -- Agreement on every point of S.
  have agree (s : T ⟶ S) : s ≫ g = s ≫ h := by
    apply inj
    calc
      (s ≫ g) ≫ f = s ≫ (g ≫ f) := Category.assoc _ _ _
      _ = s ≫ (h ≫ f) := by rw [same]
      _ = (s ≫ h) ≫ f := (Category.assoc _ _ _).symm
  -- The separator turns it into equality.
  exact equal T separates g h agree

/-- cat.points.compare.proof, step 4. -/
theorem surjectiveEpic {T : C} (separates : Separator T) (f : X ⟶ Y) (onto : PointSurjective T f) :
    Epi f := by
  constructor
  intro Z g h same
  have agree (y : T ⟶ Y) : y ≫ g = y ≫ h := by
    obtain ⟨x, hx⟩ := onto y
    calc
      y ≫ g = x ≫ (f ≫ g) := by rw [← hx, Category.assoc]
      _ = x ≫ (f ≫ h) := by rw [same]
      _ = y ≫ h := by rw [← hx, Category.assoc]
  exact equal T separates g h agree

/-- cat.points.compare.proof, all steps. -/
theorem compare {T : C} (h : Universal.Terminal T) (f : X ⟶ Y) :
    (∀ {T' : C}, Universal.Terminal T' → ∀ j : T' ⟶ T, ∃ j' : T ⟶ T', Inverse j j' ∧
      (∀ X : C, Function.LeftInverse (fun x' : T' ⟶ X => j' ≫ x') (fun x : T ⟶ X => j ≫ x) ∧
        Function.RightInverse (fun x' : T' ⟶ X => j' ≫ x') (fun x : T ⟶ X => j ≫ x)) ∧
      (∀ x : T ⟶ X, (j ≫ x) ≫ f = j ≫ (x ≫ f)) ∧
      (PointInjective T f ↔ PointInjective T' f) ∧
      (PointSurjective T f ↔ PointSurjective T' f)) ∧
    (Mono f → PointInjective T f) ∧
    (Separator T → (PointInjective T f → Mono f) ∧ (PointSurjective T f → Epi f) ∧
      (Mono f ↔ PointInjective T f)) := by
  refine ⟨fun h' j => ?_, monicPoints T f, fun s => ⟨injectiveMonic s f, surjectiveEpic s f,
    monicPoints T f, injectiveMonic s f⟩⟩
  obtain ⟨j', iso, bijection, respects⟩ := changeTerminal h h' j
  exact ⟨j', iso, bijection, respects f⟩

end General

/-! ### The order D < S -/

/-- cat.points.epic-point-surjective.witness. `false` is D and `true` is S. The example of
cat.points.point-maps is included. -/
theorem epicWitness :
    Universal.Terminal (true : Bool) ∧ Separator (true : Bool) ∧ Epi Cancellation.fileArrow ∧
    PointInjective (true : Bool) Cancellation.fileArrow ∧
    ¬ PointSurjective (true : Bool) Cancellation.fileArrow := by
  have thin {X Y : Bool} (f g : X ⟶ Y) : f = g := Subsingleton.elim _ _
  refine ⟨(terminal_iff _).mpr fun x => Bool.le_true x, parallel_equal (fun _ _ => thin) _,
    ⟨fun g h _ => thin g h⟩, fun x₁ x₂ _ => thin x₁ x₂, fun onto => ?_⟩
  -- The point of S is not reached, because D has no points.
  obtain ⟨x, _⟩ := onto (𝟙 true)
  exact Cancellation.noReturn.false x

/-- cat.points.epic-point-surjective. The claim is false. -/
theorem epicClaim : ¬ ∀ (C : Type) [Category.{0} C] (T : C), Universal.Terminal T → Separator T →
    ∀ {X Y : C} (f : X ⟶ Y), Epi f → PointSurjective T f := by
  intro claim
  obtain ⟨terminal, separates, epi, _, missed⟩ := epicWitness
  exact missed (claim Bool true terminal separates Cancellation.fileArrow epi)

/-! ### Sets -/

/-- The point that picks `x`. -/
def pick (T : Type u) {X : Type u} (x : X) : T ⟶ X := ↾(fun _ => x)

/-- cat.points.sets.proof, step 1. -/
theorem members {T : Type u} {t : T} (one : ∀ t', t' = t) {X : Type u} :
    (∀ x : X, pick T x t = x) ∧ ∀ p : T ⟶ X, p = pick T (p t) := by
  refine ⟨fun _ => rfl, fun p => ConcreteCategory.hom_ext _ _ fun t' => ?_⟩
  rw [one t']
  rfl

/-- cat.points.sets.proof, step 4. -/
theorem setSeparator {T : Type u} (t : T) : Separator T := by
  intro X Y f g different
  -- Functions that agree at every member are equal.
  have atMember : ∃ x : X, f x ≠ g x := by
    by_contra none
    exact different (ConcreteCategory.hom_ext _ _ fun x => not_not.mp fun h => none ⟨x, h⟩)
  obtain ⟨x, hx⟩ := atMember
  exact ⟨pick T x, fun same => hx (types_congr_hom same t)⟩

/-- cat.points.sets.proof, all steps. `T` is any set with exactly one member `t`. -/
theorem sets {T : Type u} {t : T} (one : ∀ t', t' = t) :
    -- 1. Members and points.
    (∀ {X : Type u}, (∀ x : X, pick T x t = x) ∧ ∀ p : T ⟶ X, p = pick T (p t)) ∧
    -- 2. Applying is composing.
    (∀ {X Y : Type u} (f : X ⟶ Y) (x : X), pick T x ≫ f = pick T (f x)) ∧
    -- 3. Another set with one member.
    (∀ {T' : Type u} {t' : T'}, (∀ s, s = t') → ∀ (j : T' ⟶ T) {X : Type u} (x : X),
      j ≫ pick T x = pick T' x ∧ (j ≫ pick T x) t' = x) ∧
    -- 4. Well-pointed.
    (Universal.Terminal T ∧ Separator T ∧ WellPointed (Type u)) ∧
    -- 5. The two conditions.
    (∀ {X Y : Type u} (f : X ⟶ Y), (PointInjective T f ↔ Function.Injective f) ∧
      (PointInjective T f ↔ Mono f) ∧ (PointSurjective T f ↔ Function.Surjective f) ∧
      (PointSurjective T f ↔ Epi f)) := by
  have terminal : Universal.Terminal T := (terminalSet T).mpr ⟨t, trivial, fun t' _ => one t'⟩
  have compose {X Y : Type u} (f : X ⟶ Y) (x : X) : pick T x ≫ f = pick T (f x) := rfl
  have value {X : Type u} {x x' : X} (h : pick T x = pick T x') : x = x' := types_congr_hom h t
  refine ⟨members one, compose, fun _ _ _ _ => ⟨rfl, rfl⟩,
    ⟨terminal, setSeparator t, T, terminal, setSeparator t⟩, fun {X Y} f => ?_⟩
  -- Step 5. Translate with steps 1 and 2.
  have injective : PointInjective T f ↔ Function.Injective f := by
    constructor
    · intro h x x' same
      have images : pick T x ≫ f = pick T x' ≫ f := by rw [compose, compose, same]
      exact value (h _ _ images)
    · intro h p p' same
      rw [(members one).2 p, (members one).2 p']
      exact congrArg (pick T) (h (types_congr_hom same t))
  have surjective : PointSurjective T f ↔ Function.Surjective f := by
    constructor
    · intro h y
      obtain ⟨p, hp⟩ := h (pick T y)
      exact ⟨p t, types_congr_hom hp t⟩
    · intro h q
      obtain ⟨x, hx⟩ := h (q t)
      refine ⟨pick T x, ?_⟩
      rw [compose, hx]
      exact ((members one).2 q).symm
  exact ⟨injective, injective.trans (Cancellation.monoSet f).symm, surjective,
    surjective.trans (Cancellation.epiSet f).symm⟩

/-! ### Groups -/

/-- The group of order two, in any universe. -/
abbrev Two : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative (ZMod 2)))

/-- The group of integers, in any universe. -/
abbrev Integers : GrpCat.{u} := GrpCat.of (ULift.{u} (Multiplicative ℤ))

/-- The identity and the trivial homomorphism of the group of order two are different. -/
theorem twoDifferent : (𝟙 Two.{u}) ≠ GrpCat.ofHom 1 := by
  intro same
  have value : (⟨Multiplicative.ofAdd 1⟩ : ULift.{u} (Multiplicative (ZMod 2))) = 1 :=
    DFunLike.congr_fun (congrArg GrpCat.Hom.hom same) ⟨Multiplicative.ofAdd 1⟩
  exact absurd (congrArg ULift.down value) (by decide)

/-- cat.points.groups.proof, step 5, for groups in any two universes. -/
theorem integerProbe {G : Type u} {H : Type w} [Group G] [Group H] (f g : G →* H) (h : f ≠ g) :
    ∃ x : G, f x ≠ g x ∧ ∃ s : Multiplicative ℤ →* G,
      (∀ n : ℤ, s (Multiplicative.ofAdd n) = x ^ n) ∧ f.comp s ≠ g.comp s := by
  have different : ∃ x : G, f x ≠ g x := by
    by_contra none
    exact h (MonoidHom.ext fun x => not_not.mp fun hx => none ⟨x, hx⟩)
  obtain ⟨x, hx⟩ := different
  -- The powers of x, by the laws of exponents.
  let s : Multiplicative ℤ →* G :=
    { toFun := fun n => x ^ n.toAdd
      map_one' := zpow_zero x
      map_mul' := fun m n => zpow_add x m.toAdd n.toAdd }
  have atOne : s (Multiplicative.ofAdd 1) = x := zpow_one x
  refine ⟨x, hx, s, fun _ => rfl, fun same => hx ?_⟩
  calc
    f x = (f.comp s) (Multiplicative.ofAdd 1) := by rw [MonoidHom.comp_apply, atOne]
    _ = (g.comp s) (Multiplicative.ofAdd 1) := by rw [same]
    _ = g x := by rw [MonoidHom.comp_apply, atOne]

theorem integersSeparate : Separator Integers.{u} := by
  intro G H f g different
  obtain ⟨_, _, s, _, hs⟩ := integerProbe f.hom g.hom fun h => different (GrpCat.hom_ext h)
  let down : ULift.{u} (Multiplicative ℤ) →* Multiplicative ℤ := MulEquiv.ulift.toMonoidHom
  refine ⟨GrpCat.ofHom (s.comp down), fun same => hs (MonoidHom.ext fun n => ?_)⟩
  exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom same) ⟨n⟩

/-- cat.points.groups.proof, all steps. `E` is any group with one element. -/
theorem groups {E : GrpCat.{u}} (one : ∀ e : E, e = 1) :
    -- 1. One point, which picks the identity element.
    (∀ G : GrpCat.{u}, ∃ p : E ⟶ G, (∀ q : E ⟶ G, q = p) ∧ ∀ e : E, p.hom e = 1) ∧
    -- 2. Both conditions hold for every homomorphism.
    (∀ {G H : GrpCat.{u}} (f : G ⟶ H), PointInjective E f ∧ PointSurjective E f) ∧
    -- 3. The two examples.
    (∀ q : Two.{u} ⟶ E, PointInjective E q ∧ ¬ Mono q) ∧
    (∀ k : E ⟶ Two.{u}, PointSurjective E k ∧ ¬ Epi k) ∧
    -- 4. Not well-pointed.
    ¬ WellPointed GrpCat.{u} ∧
    -- 5. The integers.
    Separator Integers.{u} := by
  have null : Null E := (trivialGroupExamples.1 E).2.2.mp one
  -- Step 1.
  have point (G : GrpCat.{u}) : ∃ p : E ⟶ G, (∀ q : E ⟶ G, q = p) ∧ ∀ e : E, p.hom e = 1 := by
    obtain ⟨p, only⟩ := null.1 G
    exact ⟨p, only, fun e => by rw [one e]; exact p.hom.map_one⟩
  -- Step 2. There are no two points to compare, and the only point of H is reached.
  have tests {G H : GrpCat.{u}} (f : G ⟶ H) : PointInjective E f ∧ PointSurjective E f := by
    refine ⟨fun x₁ x₂ _ => sameFrom null.1 _ _, fun y => ?_⟩
    obtain ⟨x, _⟩ := point G
    exact ⟨x, sameFrom null.1 _ _⟩
  -- Step 3.
  have notMonic (q : Two.{u} ⟶ E) : ¬ Mono q := by
    intro mono
    have same : 𝟙 Two ≫ q = GrpCat.ofHom 1 ≫ q := sameInto null.2 _ _
    exact twoDifferent (mono.right_cancellation _ _ same)
  have notEpic (k : E ⟶ Two.{u}) : ¬ Epi k := by
    intro epi
    have same : k ≫ 𝟙 Two = k ≫ GrpCat.ofHom 1 := sameFrom null.1 _ _
    exact twoDifferent (epi.left_cancellation _ _ same)
  refine ⟨point, tests, fun q => ⟨(tests q).1, notMonic q⟩, fun k => ⟨(tests k).2, notEpic k⟩,
    ?_, integersSeparate⟩
  -- Step 4. Every terminal object has one element.
  rintro ⟨T, terminal, separates⟩
  have small : ∀ x : T, x = 1 := (trivialGroupExamples.1 T).2.1.mpr terminal
  have initial : Initial T := (trivialGroupExamples.1 T).1.mp small
  obtain ⟨x, shown⟩ := separates (𝟙 Two.{u}) (GrpCat.ofHom 1) twoDifferent
  exact shown (sameFrom initial _ _)

/-! ### Loops -/

/-- cat.points.generalised, the warning. The loops `z ↦ z` and `z ↦ z²` in the circle pass through
all points, and they are different. -/
theorem loops :
    let once : C(Circle, Circle) := ⟨fun z => z, continuous_id⟩
    let twice : C(Circle, Circle) := ⟨fun z => z ^ 2, continuous_pow 2⟩
    Set.range once = Set.univ ∧ Set.range twice = Set.univ ∧ once ≠ twice := by
  intro once twice
  refine ⟨Set.eq_univ_of_forall fun z => ⟨z, rfl⟩, Set.eq_univ_of_forall fun z => ?_, fun same => ?_⟩
  · -- Half the angle gives a square root.
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine ⟨Circle.exp (t / 2), ?_⟩
    change Circle.exp (t / 2) ^ 2 = Circle.exp t
    rw [pow_two, ← Circle.exp_add, add_halves]
  · -- At −1 the values are −1 and 1.
    have value : Circle.exp Real.pi = Circle.exp Real.pi ^ 2 :=
      DFunLike.congr_fun same (Circle.exp Real.pi)
    have isOne : Circle.exp Real.pi = 1 := by
      rw [pow_two] at value
      exact left_eq_mul.mp value
    have number : (-1 : ℂ) = 1 := by
      rw [← Complex.exp_pi_mul_I, ← Circle.coe_exp, isOne, Circle.coe_one]
    norm_num at number

end Arche.Lessons.Category.PointsAndProbes

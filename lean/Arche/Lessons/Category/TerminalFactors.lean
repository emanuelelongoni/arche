import Arche.Lessons.Category.ProductArrows
import Arche.Lessons.Category.TerminalObjects

/-!
Certificates for products with a terminal or an initial factor (issue 495). In Lean, `f ≫ g` is the
prose `g ∘ f`. A product is `PairCodes.Binary`, and `pairing h a b` is the arrow `⟨a, b⟩` into it.
Mathlib's limits and its unitors are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.TerminalFactors

open CategoryTheory Arche.PairCodes Arche.Lessons.Category.Universal IsomorphismRules ProductArrows
  TerminalObjects

universe v u w t

section General

variable {C : Type u} [Category.{v} C] {T X P Q : C}

/-- cat.terminal.product-with-terminal.proof, steps 1 and 4. -/
theorem isProduct (h : Terminal T) (e : X ⟶ T) : Product e (𝟙 X) ∧ Product (𝟙 X) e := by
  constructor
  · intro S a b
    refine ⟨b, ⟨sameInto h _ _, Category.comp_id b⟩, ?_⟩
    -- The second equation says u = b.
    intro u hu
    exact (Category.comp_id u).symm.trans hu.2
  · intro S a b
    refine ⟨a, ⟨Category.comp_id a, sameInto h _ _⟩, ?_⟩
    intro u hu
    exact (Category.comp_id u).symm.trans hu.1

/-- cat.terminal.product-with-terminal.proof, steps 2 and 3. -/
theorem dropFirst (h : Terminal T) (e : X ⟶ T) {q : P ⟶ T} {π : P ⟶ X} (hP : Product q π) :
    Inverse π (pairing hP e (𝟙 X)) := by
  -- Step 2. One side, by the definition of v.
  have right : pairing hP e (𝟙 X) ≫ π = 𝟙 X := pairing_snd hP e (𝟙 X)
  -- Step 3. The other side, one projection at a time.
  have second : (π ≫ pairing hP e (𝟙 X)) ≫ π = 𝟙 P ≫ π := by
    rw [Category.assoc, right, Category.comp_id, Category.id_comp]
  have first : (π ≫ pairing hP e (𝟙 X)) ≫ q = 𝟙 P ≫ q := sameInto h _ _
  exact ⟨(hP P (𝟙 P ≫ q) (𝟙 P ≫ π)).unique ⟨first, second⟩ ⟨rfl, rfl⟩, right⟩

/-- cat.terminal.product-with-terminal.proof, step 4. The factors are exchanged. -/
theorem dropSecond (h : Terminal T) (e : X ⟶ T) {π : P ⟶ X} {q : P ⟶ T} (hP : Product π q) :
    Inverse π (pairing hP (𝟙 X) e) := by
  have right : pairing hP (𝟙 X) e ≫ π = 𝟙 X := pairing_fst hP (𝟙 X) e
  have first : (π ≫ pairing hP (𝟙 X) e) ≫ π = 𝟙 P ≫ π := by
    rw [Category.assoc, right, Category.comp_id, Category.id_comp]
  have second : (π ≫ pairing hP (𝟙 X) e) ≫ q = 𝟙 P ≫ q := sameInto h _ _
  exact ⟨(hP P (𝟙 P ≫ π) (𝟙 P ≫ q)).unique ⟨first, second⟩ ⟨rfl, rfl⟩, right⟩

/-- cat.terminal.product-with-terminal.proof, all steps. -/
theorem productWithTerminal (h : Terminal T) (X : C) :
    (∃ e : X ⟶ T, (∀ e' : X ⟶ T, e' = e) ∧ Product e (𝟙 X) ∧ Product (𝟙 X) e) ∧
    (∀ (e : X ⟶ T) {P : C} {q : P ⟶ T} {π : P ⟶ X} (hP : Product q π),
      IsIso π ∧ Inverse π (pairing hP e (𝟙 X))) ∧
    (∀ (e : X ⟶ T) {P : C} {π : P ⟶ X} {q : P ⟶ T} (hP : Product π q),
      IsIso π ∧ Inverse π (pairing hP (𝟙 X) e)) ∧
    (∀ {P P' : C} {q : P ⟶ T} {π : P ⟶ X} {π' : P' ⟶ X} {q' : P' ⟶ T}, Product q π →
      Product π' q' → Nonempty (P ≅ X) ∧ Nonempty (X ≅ P')) := by
  obtain ⟨e, only⟩ := h X
  refine ⟨⟨e, only, isProduct h e⟩, fun e _ _ _ hP => ?_, fun e _ _ _ hP => ?_,
    fun hP hP' => ?_⟩
  · exact ⟨(isIso_iff _).mpr ⟨_, dropFirst h e hP⟩, dropFirst h e hP⟩
  · exact ⟨(isIso_iff _).mpr ⟨_, dropSecond h e hP⟩, dropSecond h e hP⟩
  · have one := dropFirst h e hP
    have two := dropSecond h e hP'
    exact ⟨⟨⟨_, _, one.1, one.2⟩⟩, ⟨⟨_, _, two.2, two.1⟩⟩⟩

/-- cat.terminal.point-twice.proof. The inverse `w` of `π` is the only arrow that undoes it. -/
theorem pointTwice (h : Terminal T) (x : T ⟶ X) {q : P ⟶ T} {π : P ⟶ X} (hP : Product q π)
    {d₁ d₂ : Q ⟶ X} (hQ : Product d₁ d₂) :
    IsIso π ∧ ∀ w : X ⟶ P, Inverse π w → x ≫ w ≫ times hP hQ x (𝟙 X) = pairing hQ x x := by
  obtain ⟨e, _⟩ := h X
  have inverse := dropFirst h e hP
  refine ⟨(isIso_iff π).mpr ⟨_, inverse⟩, fun w hw => ?_⟩
  -- Step 1. The inverse as a pairing.
  have same : w = pairing hP e (𝟙 X) := by
    calc
      w = w ≫ (π ≫ pairing hP e (𝟙 X)) := by rw [inverse.1, Category.comp_id]
      _ = (w ≫ π) ≫ pairing hP e (𝟙 X) := (Category.assoc _ _ _).symm
      _ = pairing hP e (𝟙 X) := by rw [hw.2, Category.id_comp]
  -- Step 2. The point moves inside.
  have trivialPart : x ≫ e = 𝟙 T := sameInto h _ _
  have inside : x ≫ w = pairing hP (𝟙 T) x := by
    rw [same, precompose hP x e (𝟙 X), trivialPart, Category.comp_id]
  -- Step 3. The componentwise arrow moves inside.
  calc
    x ≫ w ≫ times hP hQ x (𝟙 X) = (x ≫ w) ≫ times hP hQ x (𝟙 X) := (Category.assoc _ _ _).symm
    _ = pairing hP (𝟙 T) x ≫ times hP hQ x (𝟙 X) := by rw [inside]
    _ = pairing hQ (𝟙 T ≫ x) (x ≫ 𝟙 X) := timesAfterPair hP hQ _ _ _ _
    _ = pairing hQ x x := by rw [Category.id_comp, Category.comp_id]

/-- cat.terminal.projections-epic, the case in which the claim is true. -/
theorem projectionEpic {X Y P : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} (hP : Product p₁ p₂) (h : X ⟶ Y) :
    pairing hP (𝟙 X) h ≫ p₁ = 𝟙 X ∧ Epi p₁ :=
  ⟨pairing_fst hP _ _, Cancellation.loop p₁ _ (pairing_fst hP (𝟙 X) h)⟩

/-- cat.terminal.times-identity-faithful, what the hypothesis gives. -/
theorem timesIdentity {X X' Y P P' : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {p₁' : P' ⟶ X'} {p₂' : P' ⟶ Y}
    (hP : Product p₁ p₂) (hP' : Product p₁' p₂') (f g : X ⟶ X')
    (same : times hP hP' f (𝟙 Y) = times hP hP' g (𝟙 Y)) :
    p₁ ≫ f = p₁ ≫ g ∧ (Epi p₁ → f = g) := by
  have composites : p₁ ≫ f = p₁ ≫ g := by rw [← times_fst hP hP' f (𝟙 Y), same, times_fst]
  exact ⟨composites, fun epi => epi.left_cancellation f g composites⟩

/-- cat.terminal.zero-times.witness, the last remark. -/
theorem nullTimes {Z X P : C} (h : Null Z) {q : P ⟶ Z} {π : P ⟶ X} (hP : Product q π) :
    Nonempty (P ≅ Z) ↔ Nonempty (X ≅ Z) := by
  obtain ⟨⟨drop⟩, _⟩ := (productWithTerminal h.2 X).2.2.2 hP (isProduct h.2 (h.2 X).choose).2
  exact ⟨fun ⟨i⟩ => ⟨drop.symm ≪≫ i⟩, fun ⟨i⟩ => ⟨drop ≪≫ i⟩⟩

end General

/-! ### Sets -/

/-- In sets with ordered pairs the projection reads x, its inverse adds the entry ∗, and the
composite of `cat.terminal.point-twice` sends ∗ to (x, x). -/
theorem setReading {X : Type u} (x : X) :
    let e : X ⟶ PUnit.{u+1} := ↾(fun _ => .unit)
    let point : PUnit.{u+1} ⟶ X := ↾(fun _ => x)
    let back := pairing (setBinary PUnit.{u+1} X) e (𝟙 X)
    (∀ y : X, back y = (.unit, y)) ∧ point .unit = x ∧
      times (setBinary PUnit.{u+1} X) (setBinary X X) point (𝟙 X) (.unit, x) = (x, x) ∧
      pairing (setBinary X X) point point .unit = (x, x) :=
  ⟨fun y => setPairing _ _ y, rfl, setTimes _ _ _ _, setPairing _ _ _⟩

/-- cat.terminal.projections-epic.witness, for every non-empty `X` and every empty `Y`. -/
theorem notEpic {X Y : Type u} (x : X) (empty : IsEmpty Y) :
    ¬ Epi (C := Type u) (X := X × Y) (Y := X) (↾Prod.fst) := by
  intro epi
  -- Step 1. There are no pairs.
  have none : IsEmpty (X × Y) := ⟨fun p => empty.false p.2⟩
  -- Step 2. Two different functions with the same composite.
  let f : X ⟶ ULift.{u} Bool := ↾(fun _ => ⟨false⟩)
  let g : X ⟶ ULift.{u} Bool := ↾(fun _ => ⟨true⟩)
  have same : (↾Prod.fst : (X × Y : Type u) ⟶ X) ≫ f = (↾Prod.fst : (X × Y : Type u) ⟶ X) ≫ g :=
    sameFrom ((initialSet (X × Y)).mpr none) _ _
  have equal : f = g := epi.left_cancellation f g same
  exact Bool.noConfusion (congrArg ULift.down (types_congr_hom equal x))

/-- cat.terminal.projections-epic.witness. -/
theorem projectionsEpicWitness :
    Product (C := Type u) (P := PUnit.{u+1} × PEmpty.{u+1}) (↾Prod.fst) (↾Prod.snd) ∧
    (¬ Epi (C := Type u) (X := PUnit.{u+1} × PEmpty.{u+1}) (Y := PUnit.{u+1}) (↾Prod.fst)) ∧
    (¬ ∀ {X Y P : Type u} (p₁ : P ⟶ X) (p₂ : P ⟶ Y), Product p₁ p₂ → Epi p₁) ∧
    (∀ {X Y : Type u}, X → IsEmpty Y →
      ¬ Epi (C := Type u) (X := X × Y) (Y := X) (↾Prod.fst)) ∧
    (∀ {X Y : Type u}, IsEmpty X →
      Epi (C := Type u) (X := X × Y) (Y := X) (↾Prod.fst)) := by
  have fails := notEpic PUnit.unit.{u+1} (inferInstance : IsEmpty PEmpty.{u+1})
  refine ⟨setBinary _ _, fails, fun claim => fails (claim _ _ (setBinary _ _)), notEpic,
    fun {X Y} none => ⟨fun f g _ => ?_⟩⟩
  exact sameFrom ((initialSet X).mpr none) f g

/-- cat.terminal.times-identity-faithful.witness. -/
theorem timesIdentityWitness :
    let f : PUnit.{u+1} ⟶ ULift.{u} Bool := ↾(fun _ => ⟨false⟩)
    let g : PUnit.{u+1} ⟶ ULift.{u} Bool := ↾(fun _ => ⟨true⟩)
    f ≠ g ∧ times (setBinary PUnit PEmpty) (setBinary (ULift Bool) PEmpty) f (𝟙 PEmpty) =
      times (setBinary PUnit PEmpty) (setBinary (ULift Bool) PEmpty) g (𝟙 PEmpty) := by
  intro f g
  constructor
  · intro equal
    exact Bool.noConfusion (congrArg ULift.down (types_congr_hom equal PUnit.unit))
  · have none : IsEmpty (PUnit.{u+1} × PEmpty.{u+1}) := ⟨fun p => p.2.elim⟩
    exact sameFrom ((initialSet _).mpr none) _ _

/-- cat.terminal.zero-times, the sentence on sets. -/
theorem emptyTimes {Z X P : Type u} (h : Initial Z) {q : P ⟶ Z} {π : P ⟶ X} (_ : Product q π) :
    Nonempty (P ≅ Z) := by
  have none : IsEmpty P := ⟨fun p => ((initialSet Z).mp h).false (q p)⟩
  have hP := (initialSet P).mpr none
  exact ⟨⟨q, (h P).choose, sameFrom hP _ _, sameFrom h _ _⟩⟩

/-! ### Groups -/

/-- grp.products.product-universal-property, in the category of groups. -/
theorem groupProduct (G H : GrpCat.{u}) :
    Product (P := GrpCat.of (G × H)) (GrpCat.ofHom (MonoidHom.fst G H))
      (GrpCat.ofHom (MonoidHom.snd G H)) := by
  intro S a b
  refine ⟨GrpCat.ofHom (a.hom.prod b.hom), ⟨rfl, rfl⟩, ?_⟩
  rintro u ⟨rfl, rfl⟩
  rfl

/-- cat.terminal.zero-times.witness. Both orders of the factors. -/
theorem zeroTimesWitness :
    let X := GrpCat.of (Multiplicative (ZMod 2))
    ∀ Z : GrpCat.{0}, (∀ z : Z, z = 1) → Null Z ∧
      Nonempty (GrpCat.of (Z × X) ≅ X) ∧ Nonempty (X ≅ GrpCat.of (X × Z)) ∧
      IsEmpty (GrpCat.of (Z × X) ≅ Z) ∧ IsEmpty (GrpCat.of (X × Z) ≅ Z) := by
  intro X Z one
  -- Step 1. Z is initial and terminal.
  have null : Null Z := (trivialGroupExamples.1 Z).2.2.mp one
  -- Step 2. Drop the terminal factor.
  obtain ⟨⟨left⟩, ⟨right⟩⟩ :=
    (productWithTerminal null.2 X).2.2.2 (groupProduct Z X) (groupProduct X Z)
  -- Step 3. X has two elements.
  have size : IsEmpty (X ≅ Z) := by
    refine ⟨fun i => ?_⟩
    have injective : Function.Injective i.hom.hom := by
      intro a b h
      have back (c : X) : i.inv.hom (i.hom.hom c) = c :=
        DFunLike.congr_fun (congrArg GrpCat.Hom.hom i.hom_inv_id) c
      rw [← back a, ← back b, h]
    have equal : Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd 0 :=
      injective ((one _).trans (one _).symm)
    exact absurd equal (by decide)
  exact ⟨null, ⟨left⟩, ⟨right⟩, ⟨fun i => size.false (left.symm ≪≫ i)⟩,
    ⟨fun i => size.false (right ≪≫ i)⟩⟩

/-- x.cat.terminal.product-with-an-end.solution, parts (a) to (d). -/
theorem productWithAnEnd :
    (∀ {C : Type u} [Category.{v} C] {T X : C}, Terminal T → ∀ e : X ⟶ T,
      Product e (𝟙 X) ∧ Product (𝟙 X) e) ∧
    (∀ {C : Type u} [Category.{v} C] {T X P : C}, Terminal T → ∀ e : X ⟶ T,
      (∀ {q : P ⟶ T} {π : P ⟶ X} (hP : Product q π), Inverse π (pairing hP e (𝟙 X))) ∧
      (∀ {π : P ⟶ X} {q : P ⟶ T} (hP : Product π q), Inverse π (pairing hP (𝟙 X) e))) ∧
    ((∀ G H : GrpCat.{0}, ∃ (P : GrpCat.{0}) (p : P ⟶ G) (q : P ⟶ H), Product p q) ∧
      ∃ Z X : GrpCat.{0}, Initial Z ∧
        (∀ (P : GrpCat.{0}) (p : P ⟶ Z) (q : P ⟶ X), Product p q → IsEmpty (P ≅ Z)) ∧
        (∀ (P : GrpCat.{0}) (p : P ⟶ X) (q : P ⟶ Z), Product p q → IsEmpty (P ≅ Z))) ∧
    (∀ {C : Type u} [Category.{v} C] {T X P Q : C}, Terminal T → ∀ (x : T ⟶ X) {q : P ⟶ T}
      {π : P ⟶ X} (hP : Product q π) {d₁ d₂ : Q ⟶ X} (hQ : Product d₁ d₂) (w : X ⟶ P),
      Inverse π w → x ≫ w ≫ times hP hQ x (𝟙 X) = pairing hQ x x) := by
  refine ⟨isProduct, fun h e => ⟨dropFirst h e, dropSecond h e⟩,
    ⟨fun G H => ⟨_, _, _, groupProduct G H⟩, GrpCat.of PUnit, GrpCat.of (Multiplicative (ZMod 2)),
      ?_⟩, fun h x _ _ hP _ _ hQ => (pointTwice h x hP hQ).2⟩
  obtain ⟨null, ⟨left⟩, ⟨right⟩, notLeft, notRight⟩ :=
    zeroTimesWitness (GrpCat.of PUnit) fun _ => rfl
  refine ⟨null.1, fun P p q hP => ⟨fun i => ?_⟩, fun P p q hP => ⟨fun i => ?_⟩⟩
  · obtain ⟨⟨drop⟩, _⟩ := (productWithTerminal null.2 _).2.2.2 hP
      (isProduct null.2 (null.2 _).choose).2
    exact notLeft.false (left ≪≫ drop.symm ≪≫ i)
  · obtain ⟨_, ⟨drop⟩⟩ := (productWithTerminal null.2 _).2.2.2
      (isProduct null.2 (null.2 _).choose).1 hP
    exact notRight.false (right.symm ≪≫ drop ≪≫ i)

end Arche.Lessons.Category.TerminalFactors

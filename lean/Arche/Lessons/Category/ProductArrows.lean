import Arche.Lessons.Category.InternalGroups
import Arche.Lessons.Category.Universal

/-!
Certificates for the laws of pairings and componentwise arrows (issue 494).
In Lean, `f ≫ g` is the prose `g ∘ f`. All laws are proved from `PairCodes.Binary`, the textbook
condition "exactly one arrow with the two projections". Mathlib's limits are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.ProductArrows

open CategoryTheory Arche.PairCodes

universe v u

section General

variable {C : Type u} [Category.{v} C]
variable {R S X Y Z X' Y' X'' Y'' P Q P' Q' P'' : C}
variable {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {p₁' : P' ⟶ X'} {p₂' : P' ⟶ Y'}
variable {p₁'' : P'' ⟶ X''} {p₂'' : P'' ⟶ Y''}

/-- cat.products.binary. The pairing `⟨a, b⟩` into a given product. -/
noncomputable def pairing (hP : Binary p₁ p₂) (a : S ⟶ X) (b : S ⟶ Y) : S ⟶ P :=
  (hP S a b).exists.choose

theorem pairing_fst (hP : Binary p₁ p₂) (a : S ⟶ X) (b : S ⟶ Y) : pairing hP a b ≫ p₁ = a :=
  (hP S a b).exists.choose_spec.1

theorem pairing_snd (hP : Binary p₁ p₂) (a : S ⟶ X) (b : S ⟶ Y) : pairing hP a b ≫ p₂ = b :=
  (hP S a b).exists.choose_spec.2

/-- The uniqueness half of the product property. -/
theorem recognise (hP : Binary p₁ p₂) {a : S ⟶ X} {b : S ⟶ Y} {u : S ⟶ P}
    (h₁ : u ≫ p₁ = a) (h₂ : u ≫ p₂ = b) : u = pairing hP a b :=
  (hP S a b).unique ⟨h₁, h₂⟩ ⟨pairing_fst hP a b, pairing_snd hP a b⟩

/-- cat.pairing.times. The componentwise arrow `f × g` between two given products. -/
noncomputable def times (_hP : Binary p₁ p₂) (hP' : Binary p₁' p₂') (f : X ⟶ X') (g : Y ⟶ Y') :
    P ⟶ P' := pairing hP' (p₁ ≫ f) (p₂ ≫ g)

theorem times_fst (hP : Binary p₁ p₂) (hP' : Binary p₁' p₂') (f : X ⟶ X') (g : Y ⟶ Y') :
    times hP hP' f g ≫ p₁' = p₁ ≫ f := pairing_fst hP' _ _

theorem times_snd (hP : Binary p₁ p₂) (hP' : Binary p₁' p₂') (f : X ⟶ X') (g : Y ⟶ Y') :
    times hP hP' f g ≫ p₂' = p₂ ≫ g := pairing_snd hP' _ _

/-- cat.pairing.times. The two equations hold for `f × g` and for no other arrow. -/
theorem times_spec (hP : Binary p₁ p₂) (hP' : Binary p₁' p₂') (f : X ⟶ X') (g : Y ⟶ Y') :
    (times hP hP' f g ≫ p₁' = p₁ ≫ f ∧ times hP hP' f g ≫ p₂' = p₂ ≫ g) ∧
    ∀ h : P ⟶ P', h ≫ p₁' = p₁ ≫ f → h ≫ p₂' = p₂ ≫ g → h = times hP hP' f g :=
  ⟨⟨times_fst hP hP' f g, times_snd hP hP' f g⟩, fun _ h₁ h₂ => recognise hP' h₁ h₂⟩

/-- cat.pairing.diagonal. The arrow `δ = ⟨id, id⟩`. -/
noncomputable def diagonal {d₁ d₂ : P ⟶ X} (hP : Binary d₁ d₂) : X ⟶ P :=
  pairing hP (𝟙 X) (𝟙 X)

/-- cat.pairing.diagonal. Both projections of `δ` are identities, and only `δ` has this property. -/
theorem diagonal_spec {d₁ d₂ : P ⟶ X} (hP : Binary d₁ d₂) :
    (diagonal hP ≫ d₁ = 𝟙 X ∧ diagonal hP ≫ d₂ = 𝟙 X) ∧
    ∀ h : X ⟶ P, h ≫ d₁ = 𝟙 X → h ≫ d₂ = 𝟙 X → h = diagonal hP :=
  ⟨⟨pairing_fst hP _ _, pairing_snd hP _ _⟩, fun _ h₁ h₂ => recognise hP h₁ h₂⟩

/-- cat.pairing.components.proof. -/
theorem components (hP : Binary p₁ p₂) (S : C) :
    (∀ (a a' : S ⟶ X) (b b' : S ⟶ Y),
      pairing hP a b = pairing hP a' b' ↔ a = a' ∧ b = b') ∧
    (∀ u : S ⟶ P, u = pairing hP (u ≫ p₁) (u ≫ p₂)) ∧
    𝟙 P = pairing hP p₁ p₂ := by
  refine ⟨fun a a' b b' => ⟨fun same => ?_, ?_⟩, fun u => recognise hP rfl rfl,
    recognise hP (Category.id_comp p₁) (Category.id_comp p₂)⟩
  · -- Clause 1. Follow both sides by each projection.
    have left : a = a' := calc
      a = pairing hP a b ≫ p₁ := (pairing_fst hP a b).symm
      _ = pairing hP a' b' ≫ p₁ := by rw [same]
      _ = a' := pairing_fst hP a' b'
    have right : b = b' := calc
      b = pairing hP a b ≫ p₂ := (pairing_snd hP a b).symm
      _ = pairing hP a' b' ≫ p₂ := by rw [same]
      _ = b' := pairing_snd hP a' b'
    exact ⟨left, right⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- cat.pairing.precompose.proof. -/
theorem precompose (hP : Binary p₁ p₂) (e : R ⟶ S) (f : S ⟶ X) (g : S ⟶ Y) :
    e ≫ pairing hP f g = pairing hP (e ≫ f) (e ≫ g) := by
  -- Step 1. Read the left side.
  have left : (e ≫ pairing hP f g) ≫ p₁ = e ≫ f := by rw [Category.assoc, pairing_fst]
  have right : (e ≫ pairing hP f g) ≫ p₂ = e ≫ g := by rw [Category.assoc, pairing_snd]
  -- Step 2. Uniqueness at the source R.
  exact recognise hP left right

/-- cat.pairing.times-after-pair.proof. -/
theorem timesAfterPair (hP : Binary p₁ p₂) (hP' : Binary p₁' p₂')
    (j : S ⟶ X) (k : S ⟶ Y) (f : X ⟶ X') (g : Y ⟶ Y') :
    pairing hP j k ≫ times hP hP' f g = pairing hP' (j ≫ f) (k ≫ g) := by
  -- Step 1. First projection.
  have left : (pairing hP j k ≫ times hP hP' f g) ≫ p₁' = j ≫ f := by
    rw [Category.assoc, times_fst, ← Category.assoc, pairing_fst]
  -- Step 2. Second projection.
  have right : (pairing hP j k ≫ times hP hP' f g) ≫ p₂' = k ≫ g := by
    rw [Category.assoc, times_snd, ← Category.assoc, pairing_snd]
  -- Step 3. Only one arrow has these projections.
  exact recognise hP' left right

/-- cat.pairing.diagonal-laws.proof. -/
theorem diagonalLaws {d₁ d₂ : P ⟶ X} (hP : Binary d₁ d₂) :
    (∀ {S : C} (f : S ⟶ X), f ≫ diagonal hP = pairing hP f f) ∧
    (∀ {Y Z Q : C} {q₁ : Q ⟶ Y} {q₂ : Q ⟶ Z} (hQ : Binary q₁ q₂) (f : X ⟶ Y) (g : X ⟶ Z),
      diagonal hP ≫ times hP hQ f g = pairing hQ f g) := by
  constructor
  · -- Law 1. Move f inside the pairing.
    intro S f
    unfold diagonal
    rw [precompose hP f (𝟙 X) (𝟙 X), Category.comp_id]
  · -- Law 2. The case j = k = id.
    intro Y Z Q q₁ q₂ hQ f g
    unfold diagonal
    rw [timesAfterPair hP hQ (𝟙 X) (𝟙 X) f g, Category.id_comp, Category.id_comp]

/-- cat.pairing.swap-natural.proof. Four products and two swaps. -/
theorem swapNatural {q₁ : Q ⟶ Y} {q₂ : Q ⟶ X} {q₁' : Q' ⟶ Y'} {q₂' : Q' ⟶ X'}
    (hP : Binary p₁ p₂) (hQ : Binary q₁ q₂) (hP' : Binary p₁' p₂') (hQ' : Binary q₁' q₂')
    (f : X ⟶ X') (g : Y ⟶ Y') :
    times hP hP' f g ≫ pairing hQ' p₂' p₁' = pairing hQ p₂ p₁ ≫ times hQ hQ' g f := by
  -- Step 1. The path through X' × Y'.
  have one₁ : (times hP hP' f g ≫ pairing hQ' p₂' p₁') ≫ q₁' = p₂ ≫ g := by
    rw [Category.assoc, pairing_fst, times_snd]
  have one₂ : (times hP hP' f g ≫ pairing hQ' p₂' p₁') ≫ q₂' = p₁ ≫ f := by
    rw [Category.assoc, pairing_snd, times_fst]
  -- Step 2. The path through Y × X.
  have two₁ : (pairing hQ p₂ p₁ ≫ times hQ hQ' g f) ≫ q₁' = p₂ ≫ g := by
    rw [Category.assoc, times_fst, ← Category.assoc, pairing_fst]
  have two₂ : (pairing hQ p₂ p₁ ≫ times hQ hQ' g f) ≫ q₂' = p₁ ≫ f := by
    rw [Category.assoc, times_snd, ← Category.assoc, pairing_snd]
  -- Step 3. Compare.
  exact sameReadings hQ' _ _ (one₁.trans two₁.symm) (one₂.trans two₂.symm)

/-- cat.pairing.interchange.proof. Identities, composites, and the remark on two products. -/
theorem interchange (hP : Binary p₁ p₂) :
    times hP hP (𝟙 X) (𝟙 Y) = 𝟙 P ∧
    (∀ {X' Y' P' X'' Y'' P'' : C} {p₁' : P' ⟶ X'} {p₂' : P' ⟶ Y'} {p₁'' : P'' ⟶ X''}
      {p₂'' : P'' ⟶ Y''} (hP' : Binary p₁' p₂') (hP'' : Binary p₁'' p₂'')
      (f : X ⟶ X') (j : X' ⟶ X'') (g : Y ⟶ Y') (k : Y' ⟶ Y''),
      times hP hP' f g ≫ times hP' hP'' j k = times hP hP'' (f ≫ j) (g ≫ k)) ∧
    (∀ {Q : C} {q₁ : Q ⟶ X} {q₂ : Q ⟶ Y} (hQ : Binary q₁ q₂),
      ∃! i : P ≅ Q, (i.hom ≫ q₁ = p₁ ∧ i.hom ≫ q₂ = p₂) ∧ i.hom = times hP hQ (𝟙 X) (𝟙 Y)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Clause 1.
    have left : times hP hP (𝟙 X) (𝟙 Y) ≫ p₁ = 𝟙 P ≫ p₁ := by
      rw [times_fst, Category.comp_id, Category.id_comp]
    have right : times hP hP (𝟙 X) (𝟙 Y) ≫ p₂ = 𝟙 P ≫ p₂ := by
      rw [times_snd, Category.comp_id, Category.id_comp]
    exact sameReadings hP _ _ left right
  · -- Clause 2. Push each projection through one factor at a time.
    intro X' Y' P' X'' Y'' P'' p₁' p₂' p₁'' p₂'' hP' hP'' f j g k
    have left : (times hP hP' f g ≫ times hP' hP'' j k) ≫ p₁'' =
        times hP hP'' (f ≫ j) (g ≫ k) ≫ p₁'' := calc
      _ = times hP hP' f g ≫ p₁' ≫ j := by rw [Category.assoc, times_fst]
      _ = p₁ ≫ f ≫ j := by rw [← Category.assoc, times_fst, Category.assoc]
      _ = _ := (times_fst hP hP'' _ _).symm
    have right : (times hP hP' f g ≫ times hP' hP'' j k) ≫ p₂'' =
        times hP hP'' (f ≫ j) (g ≫ k) ≫ p₂'' := calc
      _ = times hP hP' f g ≫ p₂' ≫ k := by rw [Category.assoc, times_snd]
      _ = p₂ ≫ g ≫ k := by rw [← Category.assoc, times_snd, Category.assoc]
      _ = _ := (times_snd hP hP'' _ _).symm
    exact sameReadings hP'' _ _ left right
  · -- The comparison isomorphism satisfies the equations of id × id.
    intro Q q₁ q₂ hQ
    obtain ⟨i, ⟨h₁, h₂⟩, only⟩ := comparison hP hQ
    have named : i.hom = times hP hQ (𝟙 X) (𝟙 Y) :=
      (times_spec hP hQ (𝟙 X) (𝟙 Y)).2 _ (h₁.trans (Category.comp_id _).symm)
        (h₂.trans (Category.comp_id _).symm)
    exact ⟨i, ⟨⟨h₁, h₂⟩, named⟩, fun i' h => only i' h.1⟩

end General

/-- A product with its projections, chosen for every pair of objects. -/
structure Choice (C : Type u) [Category.{v} C] where
  prod : C → C → C
  fst : ∀ X Y, prod X Y ⟶ X
  snd : ∀ X Y, prod X Y ⟶ Y
  binary : ∀ X Y, Binary (fst X Y) (snd X Y)

/-- cat.pairing.functor.proof. The chosen products and the componentwise arrows form a functor. -/
noncomputable def productFunctor {C : Type u} [Category.{v} C] (c : Choice C) : C × C ⥤ C where
  -- Endpoints.
  obj A := c.prod A.1 A.2
  map {A B} h := times (c.binary A.1 A.2) (c.binary B.1 B.2) h.1 h.2
  -- Identities, by clause 1.
  map_id A := (interchange (c.binary A.1 A.2)).1
  -- Composites, by the interchange law.
  map_comp {A B D} h k :=
    ((interchange (c.binary A.1 A.2)).2.1 (c.binary B.1 B.2) (c.binary D.1 D.2)
      h.1 k.1 h.2 k.2).symm

section Sets

open Arche.InternalGroups

/-- cat.internal.pair. Ordered pairs are a product in sets. -/
theorem setBinary (X Y : Type u) : Binary (C := Type u) (P := X × Y) (↾Prod.fst) (↾Prod.snd) :=
  sets.binary X Y

/-- cat.internal.pair. In sets the pairing lists the two values. -/
theorem setPairing {S X Y : Type u} (a : S ⟶ X) (b : S ⟶ Y) (s : S) :
    pairing (setBinary X Y) a b s = (a s, b s) :=
  Prod.ext (types_congr_hom (pairing_fst (setBinary X Y) a b) s)
    (types_congr_hom (pairing_snd (setBinary X Y) a b) s)

/-- cat.pairing.times. In sets `f × g` acts on each coordinate. -/
theorem setTimes {X Y X' Y' : Type u} (f : X ⟶ X') (g : Y ⟶ Y') (x : X) (y : Y) :
    times (setBinary X Y) (setBinary X' Y') f g (x, y) = (f x, g y) :=
  Prod.ext (types_congr_hom (times_fst (setBinary X Y) (setBinary X' Y') f g) (x, y))
    (types_congr_hom (times_snd (setBinary X Y) (setBinary X' Y') f g) (x, y))

/-- cat.pairing.diagonal. In sets the diagonal repeats its input. -/
theorem setDiagonal {X : Type u} (x : X) : diagonal (setBinary X X) x = (x, x) :=
  setPairing _ _ x

/-- cat.pairing.swap-natural. Identities in place of the swaps break the law: the two arrows send
`(1, 1)` to `(1, 0)` and `(0, 1)`. Here `true` is 1 and `false` is 0. -/
theorem notEveryIsomorphism :
    let f : Bool ⟶ Bool := 𝟙 Bool
    let g : Bool ⟶ Bool := ↾(fun _ => false)
    let h := setBinary Bool Bool
    times h h f g (true, true) = (true, false) ∧ times h h g f (true, true) = (false, true) ∧
    times h h f g ≫ 𝟙 _ ≠ 𝟙 _ ≫ times h h g f := by
  intro f g h
  have one : times h h f g (true, true) = (true, false) := setTimes f g true true
  have two : times h h g f (true, true) = (false, true) := setTimes g f true true
  refine ⟨one, two, fun same => ?_⟩
  rw [Category.comp_id, Category.id_comp] at same
  have clash := one.symm.trans ((types_congr_hom same (true, true)).trans two)
  exact Bool.noConfusion (congrArg Prod.fst clash)

/-- x.cat.pairing.feed.solution. Values in sets, then the law in every category. -/
theorem feedSolution :
    (∀ {R S X Y : Type u} (e : R ⟶ S) (f : S ⟶ X) (g : S ⟶ Y) (r : R),
      (e ≫ pairing (setBinary X Y) f g) r = (f (e r), g (e r)) ∧
      pairing (setBinary X Y) (e ≫ f) (e ≫ g) r = (f (e r), g (e r))) ∧
    (∀ {C : Type u} [Category.{v} C] {R S X Y P : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y}
      (hP : Binary p₁ p₂) (e : R ⟶ S) (f : S ⟶ X) (g : S ⟶ Y),
      e ≫ pairing hP f g = pairing hP (e ≫ f) (e ≫ g)) :=
  ⟨fun e f g r => ⟨setPairing f g (e r), setPairing (e ≫ f) (e ≫ g) r⟩,
    fun hP e f g => precompose hP e f g⟩

/-- x.cat.pairing.componentwise.solution, the table of values in sets. -/
theorem componentwiseValues {S X Y X' Y' X'' Y'' : Type u} :
    (∀ (j : S ⟶ X) (k : S ⟶ Y) (f : X ⟶ X') (g : Y ⟶ Y') (s : S),
      (pairing (setBinary X Y) j k ≫ times (setBinary X Y) (setBinary X' Y') f g) s =
        (f (j s), g (k s)) ∧
      pairing (setBinary X' Y') (j ≫ f) (k ≫ g) s = (f (j s), g (k s))) ∧
    (∀ (f : X ⟶ X) (g : Y ⟶ Y) (x : X) (y : Y),
      let o : X × Y ⟶ Y × X := pairing (setBinary Y X) (↾Prod.snd) (↾Prod.fst)
      (times (setBinary X Y) (setBinary X Y) f g ≫ o) (x, y) = (g y, f x) ∧
      (o ≫ times (setBinary Y X) (setBinary Y X) g f) (x, y) = (g y, f x)) ∧
    (∀ (f g : X ⟶ Y) (x : X),
      pairing (setBinary Y Y) f g x = (f x, g x) ∧
      (diagonal (setBinary X X) ≫ times (setBinary X X) (setBinary Y Y) f g) x = (f x, g x)) ∧
    (∀ (x : X) (y : Y), times (setBinary X Y) (setBinary X Y) (𝟙 X) (𝟙 Y) (x, y) = (x, y) ∧
      (𝟙 (X × Y) : X × Y ⟶ X × Y) (x, y) = (x, y)) ∧
    (∀ (f : X ⟶ X') (j : X' ⟶ X'') (g : Y ⟶ Y') (k : Y' ⟶ Y'') (x : X) (y : Y),
      (times (setBinary X Y) (setBinary X' Y') f g ≫
        times (setBinary X' Y') (setBinary X'' Y'') j k) (x, y) = (j (f x), k (g y)) ∧
      times (setBinary X Y) (setBinary X'' Y'') (f ≫ j) (g ≫ k) (x, y) = (j (f x), k (g y))) := by
  refine ⟨fun j k f g s => ⟨?_, setPairing _ _ s⟩, fun f g x y => ⟨?_, ?_⟩,
    fun f g x => ⟨setPairing f g x, ?_⟩, fun x y => ⟨setTimes _ _ x y, rfl⟩,
    fun f j g k x y => ⟨?_, setTimes _ _ x y⟩⟩
  · rw [types_comp_apply, setPairing, setTimes]
  · rw [types_comp_apply, setTimes, setPairing]; rfl
  · rw [types_comp_apply, setPairing]; exact setTimes g f y x
  · rw [types_comp_apply, setDiagonal, setTimes]
  · rw [types_comp_apply, setTimes, setTimes]

end Sets

/-- x.cat.pairing.componentwise.solution, the table of projections. One method proves all five
parts: both projections of the two sides agree, and the projections are jointly monic. -/
theorem componentwiseLaws {C : Type u} [Category.{v} C] :
    (∀ {S X Y X' Y' P P' : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {p₁' : P' ⟶ X'} {p₂' : P' ⟶ Y'}
      (hP : Binary p₁ p₂) (hP' : Binary p₁' p₂')
      (j : S ⟶ X) (k : S ⟶ Y) (f : X ⟶ X') (g : Y ⟶ Y'),
      pairing hP j k ≫ times hP hP' f g = pairing hP' (j ≫ f) (k ≫ g)) ∧
    (∀ {X Y P Q : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {q₁ : Q ⟶ Y} {q₂ : Q ⟶ X}
      (hP : Binary p₁ p₂) (hQ : Binary q₁ q₂) (f : X ⟶ X) (g : Y ⟶ Y)
      (o : P ⟶ Q), o ≫ q₁ = p₂ → o ≫ q₂ = p₁ →
      times hP hP f g ≫ o = o ≫ times hQ hQ g f) ∧
    (∀ {X Y P Q : C} {p₁ p₂ : P ⟶ X} {q₁ q₂ : Q ⟶ Y}
      (hP : Binary p₁ p₂) (hQ : Binary q₁ q₂) (f g : X ⟶ Y),
      pairing hQ f g = diagonal hP ≫ times hP hQ f g) ∧
    (∀ {X Y P : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} (hP : Binary p₁ p₂),
      times hP hP (𝟙 X) (𝟙 Y) = 𝟙 P) ∧
    (∀ {X Y X' Y' X'' Y'' P P' P'' : C} {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {p₁' : P' ⟶ X'}
      {p₂' : P' ⟶ Y'} {p₁'' : P'' ⟶ X''} {p₂'' : P'' ⟶ Y''}
      (hP : Binary p₁ p₂) (hP' : Binary p₁' p₂') (hP'' : Binary p₁'' p₂'')
      (f : X ⟶ X') (j : X' ⟶ X'') (g : Y ⟶ Y') (k : Y' ⟶ Y''),
      times hP hP' f g ≫ times hP' hP'' j k = times hP hP'' (f ≫ j) (g ≫ k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S X Y X' Y' P P' p₁ p₂ p₁' p₂' hP hP' j k f g
    apply sameReadings hP'
    · rw [Category.assoc, times_fst, ← Category.assoc, pairing_fst, pairing_fst]
    · rw [Category.assoc, times_snd, ← Category.assoc, pairing_snd, pairing_snd]
  · intro X Y P Q p₁ p₂ q₁ q₂ hP hQ f g o o₁ o₂
    apply sameReadings hQ
    · rw [Category.assoc, o₁, times_snd, Category.assoc, times_fst, ← Category.assoc, o₁]
    · rw [Category.assoc, o₂, times_fst, Category.assoc, times_snd, ← Category.assoc, o₂]
  · intro X Y P Q p₁ p₂ q₁ q₂ hP hQ f g
    apply sameReadings hQ
    · rw [pairing_fst, Category.assoc, times_fst, ← Category.assoc, (diagonal_spec hP).1.1,
        Category.id_comp]
    · rw [pairing_snd, Category.assoc, times_snd, ← Category.assoc, (diagonal_spec hP).1.2,
        Category.id_comp]
  · intro X Y P p₁ p₂ hP
    apply sameReadings hP
    · rw [times_fst, Category.comp_id, Category.id_comp]
    · rw [times_snd, Category.comp_id, Category.id_comp]
  · intro X Y X' Y' X'' Y'' P P' P'' p₁ p₂ p₁' p₂' p₁'' p₂'' hP hP' hP'' f j g k
    apply sameReadings hP''
    · rw [Category.assoc, times_fst, ← Category.assoc, times_fst, times_fst, Category.assoc]
    · rw [Category.assoc, times_snd, ← Category.assoc, times_snd, times_snd, Category.assoc]

end Arche.Lessons.Category.ProductArrows

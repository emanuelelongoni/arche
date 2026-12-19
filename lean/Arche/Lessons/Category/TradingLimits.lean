import Arche.Lessons.Category.Equalisers
import Arche.Lessons.Category.PullbackLaws

/-!
Products, equalisers and pullbacks from one another (issue 513). In Lean, `f ≫ g` is the prose `g ∘ f`.
All limits are the textbook conditions of `Universal`. The pairing and the diagonal arrow are those of
`ProductArrows`, for a product that is given. Mathlib's limits are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.TradingLimits

open CategoryTheory Arche.Lessons.Category.Universal PullbackLaws ProductArrows

universe v u w t

section

variable {C : Type u} [Category.{v} C] {X Y P One : C}

/-- A pullback for every pair of arrows with a common target. -/
def HasPullbacks (C : Type u) [Category.{v} C] : Prop :=
  ∀ {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z), ∃ (P : C) (p : P ⟶ X) (q : P ⟶ Y), Pullback f g p q

/-- cat.pullback-laws.over-terminal.proof step 1. Every pair commutes over a terminal object. -/
theorem everyPair (one : Terminal One) (bx : X ⟶ One) (by' : Y ⟶ One) {T : C} (a : T ⟶ X)
    (b : T ⟶ Y) : a ≫ bx = b ≫ by' := by
  obtain ⟨t, only⟩ := one T
  exact (only _).trans (only _).symm

/-- cat.pullback-laws.over-terminal.proof step 2. The two definitions agree. -/
theorem overTerminal (one : Terminal One) (bx : X ⟶ One) (by' : Y ⟶ One) (p : P ⟶ X) (q : P ⟶ Y) :
    Product p q ↔ Pullback bx by' p q :=
  ⟨fun h => ⟨everyPair one bx by' p q, fun T a b _ => h T a b⟩,
    fun h T a b => h.mediate T a b (everyPair one bx by' a b)⟩

/-- cat.pullback-laws.over-terminal.proof step 3. Products exist. -/
theorem productsExist (one : Terminal One) (all : HasPullbacks C) (X Y : C) :
    ∃ (P : C) (p : P ⟶ X) (q : P ⟶ Y), Product p q := by
  obtain ⟨bx, _⟩ := one X
  obtain ⟨by', _⟩ := one Y
  obtain ⟨P, p, q, h⟩ := all bx by'
  exact ⟨P, p, q, (overTerminal one bx by' p q).mpr h⟩

/-- cat.pullback-laws.over-terminal, both clauses. -/
theorem overTerminalBoth (one : Terminal One) :
    (∀ {X Y P : C} (bx : X ⟶ One) (by' : Y ⟶ One) (p : P ⟶ X) (q : P ⟶ Y),
      Product p q ↔ Pullback bx by' p q) ∧
    (HasPullbacks C → ∀ X Y : C, ∃ (P : C) (p : P ⟶ X) (q : P ⟶ Y), Product p q) :=
  ⟨fun bx by' p q => overTerminal one bx by' p q, productsExist one⟩

/-- cat.pullback-laws.equal-legs.proof. -/
theorem equalLegs {E : C} (f g : X ⟶ Y) (e : E ⟶ X) (h : Pullback f g e e) : Equaliser e f g := by
  -- Step 1. A fork.
  refine ⟨h.comm, fun W k hk => ?_⟩
  -- Step 2. The pair `k`, `k` has exactly one factor.
  obtain ⟨x, hx, only⟩ := h.mediate W k k hk
  exact ⟨x, hx.1, fun y hy => only y ⟨hy, hy⟩⟩

/-- cat.pullback-laws.equalisers.proof steps 1 to 3. -/
theorem equaliserFromPullback {Q E : C} {d₁ d₂ : Q ⟶ Y} (hQ : Product d₁ d₂) (f g : X ⟶ Y) (e : E ⟶ X)
    (q : E ⟶ Y) (h : Pullback (pairing hQ f g) (diagonal hQ) e q) :
    Equaliser e f g ∧ q = e ≫ f ∧ q = e ≫ g := by
  -- Step 1. Compose with the two projections.
  have first : e ≫ f = q := by
    calc
      e ≫ f = (e ≫ pairing hQ f g) ≫ d₁ := by rw [Category.assoc, pairing_fst]
      _ = (q ≫ diagonal hQ) ≫ d₁ := by rw [h.comm]
      _ = q := by rw [Category.assoc, (diagonal_spec hQ).1.1, Category.comp_id]
  have second : e ≫ g = q := by
    calc
      e ≫ g = (e ≫ pairing hQ f g) ≫ d₂ := by rw [Category.assoc, pairing_snd]
      _ = (q ≫ diagonal hQ) ≫ d₂ := by rw [h.comm]
      _ = q := by rw [Category.assoc, (diagonal_spec hQ).1.2, Category.comp_id]
  refine ⟨⟨first.trans second.symm, fun W k hk => ?_⟩, first.symm, second.symm⟩
  -- Step 2. A fork gives a commuting pair.
  have pair : k ≫ pairing hQ f g = (k ≫ f) ≫ diagonal hQ := by
    calc
      k ≫ pairing hQ f g = pairing hQ (k ≫ f) (k ≫ g) := precompose hQ k f g
      _ = pairing hQ (k ≫ f) (k ≫ f) := by rw [← hk]
      _ = (k ≫ f) ≫ diagonal hQ := ((diagonalLaws hQ).1 (k ≫ f)).symm
  -- Step 3. The first equation implies the second.
  obtain ⟨x, hx, only⟩ := h.mediate W k (k ≫ f) pair
  refine ⟨x, hx.1, fun y hy => only y ⟨hy, ?_⟩⟩
  calc
    y ≫ q = (y ≫ e) ≫ f := by rw [← first, Category.assoc]
    _ = k ≫ f := by rw [hy]

end

/-- cat.pullback-laws.equalisers.proof step 4. The whole category. -/
theorem equalisersExist {C : Type u} [Category.{v} C] {One : C} (one : Terminal One)
    (all : HasPullbacks C) {X Y : C} (f g : X ⟶ Y) : ∃ (E : C) (e : E ⟶ X), Equaliser e f g := by
  obtain ⟨Q, d₁, d₂, hQ⟩ := productsExist one all Y Y
  obtain ⟨E, e, q, h⟩ := all (pairing hQ f g) (diagonal hQ)
  exact ⟨E, e, (equaliserFromPullback hQ f g e q h).1⟩

/-- cat.pullback-laws.equalisers, both clauses, and the remark on sets. -/
theorem equalisers :
    (∀ {C : Type u} [Category.{v} C] {X Y Q E : C} {d₁ d₂ : Q ⟶ Y} (hQ : Product d₁ d₂) (f g : X ⟶ Y)
      (e : E ⟶ X) (q : E ⟶ Y), Pullback (pairing hQ f g) (diagonal hQ) e q →
      Equaliser e f g ∧ q = e ≫ f ∧ q = e ≫ g) ∧
    (∀ {C : Type u} [Category.{v} C] {One : C}, Terminal One → HasPullbacks C →
      ∀ {X Y : C} (f g : X ⟶ Y), ∃ (E : C) (e : E ⟶ X), Equaliser e f g) ∧
    ∀ {X : Type w} {Y : Type t} (f g : X → Y) (x : X) (y : Y),
      (f x, g x) = (y, y) ↔ f x = g x ∧ y = f x := by
  refine ⟨fun hQ f g e q => equaliserFromPullback hQ f g e q, fun one all _ _ => equalisersExist one all,
    fun f g x y => ?_⟩
  rw [Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.trans h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm.trans h.2.symm⟩⟩

/-- cat.pullback-laws.every-equaliser.witness, the claim refuted, and the general reason. -/
theorem everyEqualiser :
    -- Step 1. An equaliser.
    Equaliser (𝟙 Bool) (↾toPoint Bool) (↾toPoint Bool) ∧
    -- Step 2. No pullback.
    ¬ Pullback (↾toPoint Bool) (↾toPoint Bool) (𝟙 Bool) (𝟙 Bool) ∧
    (¬ ∀ {X Y E : Type} (f g : X ⟶ Y) (e : E ⟶ X), Equaliser e f g → Pullback f g e e) ∧
    -- The general reason.
    ∀ {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y),
      (Pullback f f (𝟙 X) (𝟙 X) ↔ Mono f) ∧ Equaliser (𝟙 X) f f := by
  have same : Equaliser (𝟙 Bool) (↾toPoint Bool) (↾toPoint Bool) :=
    ((Equalisers.equalPair.{1, 0, 0} Type).1 _ _).mpr rfl
  have fails : ¬ Pullback (↾toPoint Bool) (↾toPoint Bool) (𝟙 Bool) (𝟙 Bool) := by
    intro h
    let a : PUnit ⟶ Bool := ↾(fun _ => false)
    let b : PUnit ⟶ Bool := ↾(fun _ => true)
    obtain ⟨x, ⟨ha, hb⟩, _⟩ := h.mediate PUnit a b rfl
    have equal : a = b := ha.symm.trans hb
    exact Bool.noConfusion (types_congr_hom equal PUnit.unit)
  exact ⟨same, fails, fun claim => fails (claim _ _ _ same),
    fun f => ⟨(monicTest f).symm, ((Equalisers.equalPair.{u, v, 0} _).1 f f).mpr rfl⟩⟩

end Arche.Lessons.Category.TradingLimits

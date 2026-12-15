import Mathlib.CategoryTheory.Types.Basic

/-! Pairing by equations. In Lean, u ≫ p reads as p ∘ u in the study route. -/

open CategoryTheory

universe v u

namespace Arche.PairCodes

section
variable {C : Type u} [Category.{v} C] {X Y P Q : C}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {q₁ : Q ⟶ X} {q₂ : Q ⟶ Y}

/-- Each request admits exactly one translation. -/
def Binary (p₁ : P ⟶ X) (p₂ : P ⟶ Y) : Prop :=
  ∀ (S : C) (a : S ⟶ X) (b : S ⟶ Y),
    ∃! u : S ⟶ P, u ≫ p₁ = a ∧ u ≫ p₂ = b

/-- Step 1. Stay at home. -/
theorem stay (hP : Binary p₁ p₂) (r : P ⟶ P)
    (left : r ≫ p₁ = p₁) (right : r ≫ p₂ = p₂) : r = 𝟙 P :=
  (hP P p₁ p₂).unique ⟨left, right⟩ ⟨Category.id_comp p₁, Category.id_comp p₂⟩

/-- Smith 39, direct proof. Only the two projection-compatible triangles matter. -/
theorem comparison (hP : Binary p₁ p₂) (hQ : Binary q₁ q₂) :
    ∃! i : P ≅ Q, i.hom ≫ q₁ = p₁ ∧ i.hom ≫ q₂ = p₂ := by
  -- 2. Travel each way.
  obtain ⟨f, ⟨f₁, f₂⟩, only⟩ := hQ P p₁ p₂
  obtain ⟨g, ⟨g₁, g₂⟩, _⟩ := hP Q q₁ q₂
  -- 3. Check both readings on each round trip.
  have homeP : f ≫ g = 𝟙 P := by
    apply stay hP
    · rw [Category.assoc, g₁, f₁]
    · rw [Category.assoc, g₂, f₂]
  have homeQ : g ≫ f = 𝟙 Q := by
    apply stay hQ
    · rw [Category.assoc, f₁, g₁]
    · rw [Category.assoc, f₂, g₂]
  -- 4. Even among all arrows the forward map was forced.
  refine ⟨⟨f, g, homeP, homeQ⟩, ⟨f₁, f₂⟩, ?_⟩
  intro j hj
  exact Iso.ext (only j.hom hj)

end

/-- Smith 47. Both arrows solve the request made from the first arrow. -/
theorem sameReadings {C : Type u} [Category.{v} C] {S P X Y : C}
    {p₁ : P ⟶ X} {p₂ : P ⟶ Y} (hP : Binary p₁ p₂) (r s : S ⟶ P)
    (h₁ : r ≫ p₁ = s ≫ p₁) (h₂ : r ≫ p₂ = s ≫ p₂) : r = s := by
  let a := r ≫ p₁
  let b := r ≫ p₂
  have request : r ≫ p₁ = a ∧ r ≫ p₂ = b := ⟨rfl, rfl⟩
  have rival : s ≫ p₁ = a ∧ s ≫ p₂ = b := ⟨h₁.symm, h₂.symm⟩
  exact (hP S a b).unique request rival

/-- Remove both instructions. Every arrow satisfies the empty list of equations. -/
theorem emptyTest {C : Type u} [Category.{v} C] (T : C) (X : Empty → C)
    (p : ∀ i, T ⟶ X i) :
    (∀ (S : C) (a : ∀ i, S ⟶ X i), ∃! u : S ⟶ T, ∀ i, u ≫ p i = a i) ↔
      (∀ S : C, ∃! _ : S ⟶ T, True) := by
  constructor
  · intro test S
    obtain ⟨f, _, only⟩ := test S (fun i => Empty.elim i)
    exact ⟨f, trivial, fun g _ => only g (fun i => Empty.elim i)⟩
  · intro terminal S _
    obtain ⟨f, _, only⟩ := terminal S
    exact ⟨f, (fun i => Empty.elim i), fun g _ => only g trivial⟩

/-- All functions to a singleton must send each input to its sole member. -/
theorem singletonTerminal (S : Type) : ∃! _ : S ⟶ Unit, True := by
  refine ⟨↾(fun _ => ()), trivial, ?_⟩
  intro g _
  apply ConcreteCategory.hom_ext
  intro s
  exact Subsingleton.elim _ _

abbrev Setting := Bool × Bool

inductive Stop where
  | north | east | south | west
  deriving DecidableEq

open Stop

def lamps : Stop → Setting
  | north => (false, false)
  | east  => (false, true)
  | south => (true, true)
  | west  => (true, false)

def turn : Setting → Stop
  | (false, false) => north
  | (false, true)  => east
  | (true, true)   => south
  | (true, false)  => west

def left : Stop ⟶ Bool := ↾(fun d => (lamps d).1)
def right : Stop ⟶ Bool := ↾(fun d => (lamps d).2)

theorem table :
    lamps north = (false, false) ∧ lamps east = (false, true) ∧
    lamps south = (true, true) ∧ lamps west = (true, false) ∧
    (∀ s, lamps (turn s) = s) ∧ (∀ d, turn (lamps d) = d) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rintro ⟨x, y⟩
    cases x <;> cases y <;> rfl
  · intro d
    cases d <;> rfl

theorem rightOnly (d : Stop) :
    (left d = false ↔ d = north ∨ d = east) ∧
    ((left d = false ∧ right d = true) ↔ d = east) := by
  have first : left d = false ↔ d = north ∨ d = east := by
    cases d <;> decide
  refine ⟨first, ?_⟩
  rw [first]
  constructor
  · rintro ⟨rfl | rfl, lit⟩
    · contradiction
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, rfl⟩

def first : Setting ⟶ Bool := ↾Prod.fst
def second : Setting ⟶ Bool := ↾Prod.snd

/-- The two different failures concern two different requests. -/
theorem rewired :
    Nonempty (Setting ≃ Stop) ∧
    (∀ d, left d = false ↔ d = north ∨ d = east) ∧
    (¬ ∃ d, left d = false ∧ left d = true) ∧
    (∀ d, (left d = false ∧ left d = false) ↔ d = north ∨ d = east) ∧
    north ≠ east ∧ ¬ Binary left left := by
  have dark := fun d => (rightOnly d).1
  have missing : ¬ ∃ d, left d = false ∧ left d = true := by
    rintro ⟨d, off, lit⟩
    exact Bool.false_ne_true (off.symm.trans lit)
  have bothOff : ∀ d, (left d = false ∧ left d = false) ↔ d = north ∨ d = east :=
    fun d => ⟨fun h => (dark d).mp h.1, fun h => ⟨(dark d).mpr h, (dark d).mpr h⟩⟩
  obtain ⟨_, _, _, _, decode, encode⟩ := table
  have count : Setting ≃ Stop := ⟨turn, lamps, decode, encode⟩
  refine ⟨⟨count⟩, dark, missing, bothOff, by decide, ?_⟩
  intro product
  obtain ⟨u, ⟨one, two⟩, _⟩ := product Setting first second
  exact missing ⟨u (false, true), types_congr_hom one (false, true),
    types_congr_hom two (false, true)⟩

/-- The two columns of the script supply the two entries of a setting. -/
theorem switches : Binary first second := by
  intro S a b
  refine ⟨↾(fun s => (a s, b s)), ⟨rfl, rfl⟩, ?_⟩
  rintro v ⟨one, two⟩
  apply ConcreteCategory.hom_ext
  intro s
  exact Prod.ext (types_congr_hom one s) (types_congr_hom two s)

/-- Looking up a pair recovers both readings. -/
theorem lookup (S : Type) (a b : S ⟶ Bool) :
    let u : S ⟶ Stop := ↾(fun s => turn (a s, b s))
    u ≫ left = a ∧ u ≫ right = b := by
  obtain ⟨_, _, _, _, decode, _⟩ := table
  intro u
  constructor
  · apply ConcreteCategory.hom_ext
    intro s
    exact congrArg Prod.fst (decode (a s, b s))
  · apply ConcreteCategory.hom_ext
    intro s
    exact congrArg Prod.snd (decode (a s, b s))

/-- The requested row is unique at each cue, hence the translation is unique. -/
theorem dial : Binary left right := by
  intro S a b
  refine ⟨↾(fun s => turn (a s, b s)), lookup S a b, ?_⟩
  rintro v ⟨one, two⟩
  apply ConcreteCategory.hom_ext
  intro s
  have row : lamps (v s) = (a s, b s) :=
    Prod.ext (types_congr_hom one s) (types_congr_hom two s)
  obtain ⟨_, _, _, _, _, encode⟩ := table
  exact (encode (v s)).symm.trans (congrArg turn row)

/-- Apply the comparison and identify its two directions using the pairing equations. -/
theorem theatre : ∃! i : Setting ≅ Stop,
    i.hom ≫ left = first ∧ i.hom ≫ right = second ∧
    (∀ s, i.hom s = turn s) ∧ (∀ d, i.inv d = lamps d) := by
  obtain ⟨i, ⟨one, two⟩, only⟩ := comparison switches dial
  have forward : i.hom = ↾turn :=
    (dial Setting first second).unique ⟨one, two⟩ (lookup Setting first second)
  have back : i.inv = ↾lamps := by
    apply (switches Stop left right).unique _ ⟨rfl, rfl⟩
    constructor
    · rw [← one, ← Category.assoc, i.inv_hom_id, Category.id_comp]
    · rw [← two, ← Category.assoc, i.inv_hom_id, Category.id_comp]
  refine ⟨i, ⟨one, two, types_congr_hom forward, types_congr_hom back⟩, ?_⟩
  exact fun j h => only j ⟨h.1, h.2.1⟩

end Arche.PairCodes

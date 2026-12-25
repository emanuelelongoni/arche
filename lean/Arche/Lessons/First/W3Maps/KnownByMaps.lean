import Arche.Lessons.Category.ConcreteCategories
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-!
An object is known by the maps into it, and counting the maps is not enough. In Lean `f ≫ g` is the
prose `g ∘ f`. Mathlib's Yoneda lemma is not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W3Maps.KnownByMaps

open CategoryTheory Arche.Lessons.Category.ConcreteCategories Arche.Lessons.Category.Thin

universe u v

section Known

variable {C : Type u} [Category.{v} C] {A B : C}

/-- The rules `τ` respect composition: `τ_Y (g ∘ h) = τ_X (g) ∘ h`. -/
def Respects (τ : ∀ X : C, (X ⟶ A) → (X ⟶ B)) : Prop :=
  ∀ (X Y : C) (h : Y ⟶ X) (g : X ⟶ A), τ Y (h ≫ g) = h ≫ τ X g

/-- Step 1. The value at the identity of `A` decides every other value. -/
theorem identityDecides {τ : ∀ X : C, (X ⟶ A) → (X ⟶ B)} (hτ : Respects τ) (X : C) (g : X ⟶ A) :
    τ X g = g ≫ τ A (𝟙 A) := by
  calc
    τ X g = τ X (g ≫ 𝟙 A) := by rw [Category.comp_id]
    _ = g ≫ τ A (𝟙 A) := hτ A X g (𝟙 A)

/-- Step 2. No other arrow has this property. -/
theorem noOther {τ : ∀ X : C, (X ⟶ A) → (X ⟶ B)} (j' : A ⟶ B)
    (h : ∀ (X : C) (g : X ⟶ A), τ X g = g ≫ j') : j' = τ A (𝟙 A) := by
  have at_one : τ A (𝟙 A) = 𝟙 A ≫ j' := h A (𝟙 A)
  exact (at_one.trans (Category.id_comp j')).symm

/-- Step 3. An arrow `i` with `τ_B (i) = 1_B` is an inverse of `j`. Only `A` and `B` occur. -/
theorem twoSided {τ : ∀ X : C, (X ⟶ A) → (X ⟶ B)} (hτ : Respects τ)
    (surj : Function.Surjective (τ B)) (inj : Function.Injective (τ A)) :
    ∃ i : B ⟶ A, τ A (𝟙 A) ≫ i = 𝟙 A ∧ i ≫ τ A (𝟙 A) = 𝟙 B := by
  obtain ⟨i, hi⟩ := surj (𝟙 B)
  have right : i ≫ τ A (𝟙 A) = 𝟙 B := (identityDecides hτ B i).symm.trans hi
  refine ⟨i, inj ?_, right⟩
  calc
    τ A (τ A (𝟙 A) ≫ i) = (τ A (𝟙 A) ≫ i) ≫ τ A (𝟙 A) := identityDecides hτ A _
    _ = τ A (𝟙 A) ≫ (i ≫ τ A (𝟙 A)) := Category.assoc _ _ _
    _ = τ A (𝟙 A) ≫ 𝟙 B := by rw [right]
    _ = τ A (𝟙 A) := Category.comp_id _

/-- `cat.maps.known-by-maps.proof`. Part (a): exactly one arrow `j` gives all the `τ_X`, and it is
`τ_A (1_A)`. Part (b): every such `j` is an isomorphism. -/
theorem knownByMaps (τ : ∀ X : C, (X ⟶ A) → (X ⟶ B)) (bij : ∀ X, Function.Bijective (τ X))
    (hτ : ∀ (X Y : C) (h : Y ⟶ X) (g : X ⟶ A), τ Y (h ≫ g) = h ≫ τ X g) :
    (∃! j : A ⟶ B, ∀ (X : C) (g : X ⟶ A), τ X g = g ≫ j) ∧
    (∀ (X : C) (g : X ⟶ A), τ X g = g ≫ τ A (𝟙 A)) ∧
    ∀ j : A ⟶ B, (∀ (X : C) (g : X ⟶ A), τ X g = g ≫ j) → IsIso j := by
  refine ⟨⟨τ A (𝟙 A), identityDecides hτ, noOther⟩, identityDecides hτ, fun j hj => ?_⟩
  rw [noOther j hj]
  exact ⟨twoSided hτ (bij B).2 (bij A).1⟩

/-- The closing remark of `cat.maps.known-by-maps.proof`: with all arrows reversed, an object is
known by the arrows out of it. -/
theorem knownByMapsOut (τ : ∀ X : C, (A ⟶ X) → (B ⟶ X)) (bij : ∀ X, Function.Bijective (τ X))
    (hτ : ∀ (X Y : C) (h : X ⟶ Y) (g : A ⟶ X), τ Y (g ≫ h) = τ X g ≫ h) :
    (∃! j : B ⟶ A, ∀ (X : C) (g : A ⟶ X), τ X g = j ≫ g) ∧ IsIso (τ A (𝟙 A)) := by
  have decides : ∀ (X : C) (g : A ⟶ X), τ X g = τ A (𝟙 A) ≫ g := fun X g => by
    rw [← hτ A X g (𝟙 A), Category.id_comp]
  refine ⟨⟨τ A (𝟙 A), decides, fun j' h => ?_⟩, ?_⟩
  · exact ((h A (𝟙 A)).trans (Category.comp_id j')).symm
  · obtain ⟨i, hi⟩ := (bij B).2 (𝟙 B)
    have left : τ A (𝟙 A) ≫ i = 𝟙 B := (decides B i).symm.trans hi
    refine ⟨i, left, (bij A).1 ?_⟩
    rw [decides A (i ≫ τ A (𝟙 A)), ← Category.assoc, left, Category.id_comp]

end Known

/-! ### Two objects with four arrows each way -/

/-- The two objects. -/
inductive Two
  | A
  | B
  deriving DecidableEq, Fintype

/-- The function `f` with `f 0 = 0`, `f 1 = 0` and `f 2 = 1`. -/
def f : Fin 3 → Fin 3 := ![0, 0, 1]

/-- The allowed functions: the constant functions everywhere, the identity function from an object to
itself, and `f` from an object to the other one. -/
def Allowed (X Y : Two) (k : Fin 3 → Fin 3) : Prop :=
  (∃ c, k = fun _ => c) ∨ (X = Y ∧ k = fun x => x) ∨ (X ≠ Y ∧ k = f)

/-- `f ∘ f` is constant with the value `0`. -/
theorem f_twice : f ∘ f = fun _ => 0 := by
  funext x
  fin_cases x <;> rfl

/-- Identity functions are allowed, and composites stay in the list. -/
theorem allowed_concrete : IsConcrete (fun _ : Two => Fin 3) Allowed where
  one _ := .inr (.inl ⟨rfl, rfl⟩)
  comp X Y Z k l hk hl := by
    rcases hk with ⟨c, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hXY, rfl⟩
    · exact .inl ⟨l c, rfl⟩
    · exact hl
    · rcases hl with ⟨c, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hYZ, rfl⟩
      · exact .inl ⟨c, rfl⟩
      · exact .inr (.inr ⟨hXY, rfl⟩)
      · exact .inl ⟨0, f_twice⟩

/-- The four arrows from `X` to `Y`: three constant functions and one more. -/
def four (X Y : Two) : Option (Fin 3) → Arrow (U := fun _ : Two => Fin 3) Allowed X Y
  | some c => ⟨fun _ => c, .inl ⟨c, rfl⟩⟩
  | none => if h : X = Y then ⟨fun x => x, .inr (.inl ⟨h, rfl⟩)⟩ else ⟨f, .inr (.inr ⟨h, rfl⟩)⟩

/-- The list has no repetition and is complete. -/
theorem four_bijective (X Y : Two) : Function.Bijective (four X Y) := by
  constructor
  · have ne_id : ∀ c : Fin 3, (fun _ : Fin 3 => c) ≠ fun x => x := by decide
    have ne_f : ∀ c : Fin 3, (fun _ : Fin 3 => c) ≠ f := by decide
    have last : ∀ c, four X Y (some c) ≠ four X Y none := by
      intro c h
      have h' := congrArg Arrow.fn h
      by_cases e : X = Y
      · simp only [four, dite_eq_left e] at h'
        exact ne_id c h'
      · simp only [four, dite_eq_right e] at h'
        exact ne_f c h'
    rintro (_ | c) (_ | d) h
    · rfl
    · exact (last d h.symm).elim
    · exact (last c h).elim
    · exact congrArg some (congrFun (congrArg Arrow.fn h) 0)
  · rintro ⟨k, hk⟩
    rcases hk with ⟨c, rfl⟩ | ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact ⟨some c, rfl⟩
    · exact ⟨none, by simp only [four, dite_eq_left e]⟩
    · exact ⟨none, by simp only [four, dite_eq_right e]⟩

/-- Between any two objects, equal or not, there are four arrows. -/
theorem count (X Y : Two) :
    Finite (Arrow (U := fun _ : Two => Fin 3) Allowed X Y) ∧
      Nat.card (Arrow (U := fun _ : Two => Fin 3) Allowed X Y) = 4 := by
  have e := Equiv.ofBijective _ (four_bijective X Y)
  refine ⟨Finite.of_equiv _ e, ?_⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

/-- No allowed function between different objects is injective. -/
theorem not_injective {X Y : Two} (h : X ≠ Y) {k : Fin 3 → Fin 3} (hk : Allowed X Y k) :
    ¬ Function.Injective k := by
  intro inj
  rcases hk with ⟨c, rfl⟩ | ⟨e, _⟩ | ⟨_, rfl⟩
  · exact absurd (inj (a₁ := 0) (a₂ := 1) rfl) (by decide)
  · exact h e
  · exact absurd (inj (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- `cat.maps.false-counting.witness`. The allowed functions form a category `K` under composition of
functions. Between any two objects there are exactly four arrows, so the counts of the claim agree.
But no arrow from `A` to `B` is injective, and `A` and `B` are not isomorphic. No bijections between
the arrows into `A` and the arrows into `B` respect composition. The last clause is the negation of
the refuted claim. -/
theorem falseCounting :
    (∃ K : CatOn (Arrow (U := fun _ : Two => Fin 3) Allowed),
      (∀ X x, (K.id X).fn x = x) ∧
      (∀ X Y Z (k : Arrow Allowed X Y) (l : Arrow Allowed Y Z), (K.comp k l).fn = l.fn ∘ k.fn) ∧
      (∀ X Y, Finite (Arrow (U := fun _ : Two => Fin 3) Allowed X Y) ∧
        Nat.card (Arrow (U := fun _ : Two => Fin 3) Allowed X Y) = 4) ∧
      (∀ k : Arrow (U := fun _ : Two => Fin 3) Allowed Two.A Two.B, ¬ Function.Injective k.fn) ∧
      (letI := K.toCategory;
        ¬ Nonempty (Two.A ≅ Two.B) ∧
        ¬ ∃ τ : ∀ X : Two, (X ⟶ Two.A) → (X ⟶ Two.B),
          (∀ X, Function.Bijective (τ X)) ∧ Respects τ)) ∧
    ¬ ∀ (C : Type) [Category.{0} C], (∀ X Y : C, Finite (X ⟶ Y)) → ∀ A B : C,
      (∀ X : C, Nat.card (X ⟶ A) = Nat.card (X ⟶ B)) → Nonempty (A ≅ B) := by
  obtain ⟨K, one, comp, -⟩ := laws allowed_concrete
  have noInj (k : Arrow (U := fun _ : Two => Fin 3) Allowed Two.A Two.B) :
      ¬ Function.Injective k.fn := not_injective (by decide) k.adm
  let := K.toCategory
  have noIso : ¬ Nonempty (Two.A ≅ Two.B) := by
    rintro ⟨e⟩
    apply noInj e.hom
    have back : K.comp e.hom e.inv = K.id Two.A := e.hom_inv_id
    have undo (x : Fin 3) : (Arrow.fn e.inv) ((Arrow.fn e.hom) x) = x := by
      have h := congrFun (comp _ _ _ e.hom e.inv) x
      rw [back, one] at h
      exact h.symm
    exact Function.LeftInverse.injective undo
  refine ⟨⟨K, one, comp, count, noInj, noIso, ?_⟩, fun claim => noIso ?_⟩
  · rintro ⟨τ, bij, hτ⟩
    have iso := (knownByMaps τ bij hτ).2.2 _ (identityDecides hτ)
    exact noIso ⟨@asIso _ _ _ _ _ iso⟩
  · exact claim Two (fun X Y => (count X Y).1) Two.A Two.B
      fun X => (count X Two.A).2.trans (count X Two.B).2.symm

end Arche.Lessons.First.W3Maps.KnownByMaps

import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatAMapForgets.Claim4

/-!
Certificate for the claim `m4` of `dev.set.maps.quotient.what-a-map-forgets`: the universal
property, for every set `Q` that does the work of a quotient, and the two examples for parity.
-/

open Function

universe u v w

/-- `Q` with `q : X → Q` does the work of a quotient of `X` by `r`. -/
def DoesWork {X : Type u} {Q : Type v} (r : X → X → Prop) (q : X → Q) : Prop :=
  Surjective q ∧ ∀ x y, q x = q y ↔ r x y

/-- The maps `X → Y` that have equal values on related elements. -/
abbrev Respecting {X : Type u} (r : X → X → Prop) (Y : Type w) : Type (max u w) :=
  {f : X → Y // ∀ x y, r x y → f x = f y}

/-- Composing with `q` sends a map from `Q` to a map from `X` with equal values on related
elements. -/
def compose {X : Type u} {Q : Type v} {r : X → X → Prop} {q : X → Q} (h : DoesWork r q)
    (Y : Type w) (g : Q → Y) : Respecting r Y :=
  ⟨g ∘ q, fun x y xy => congrArg g ((h.2 x y).2 xy)⟩

theorem compose_bijective {X : Type u} {Q : Type v} {r : X → X → Prop} {q : X → Q}
    (h : DoesWork r q) (Y : Type w) : Bijective (compose h Y) := by
  constructor
  · intro g g' e
    exact h.1.injective_comp_right (congrArg Subtype.val e)
  · rintro ⟨f, hf⟩
    -- every element of `Q` is `q x` for some `x`, and any such `x` gives the same value
    choose s hs using h.1
    exact ⟨fun o => f (s o), Subtype.ext (funext fun x => hf _ _ ((h.2 _ _).1 (hs (q x))))⟩

/-- Both even or both odd. -/
def parity (x y : ℤ) : Prop := (Even x ∧ Even y) ∨ (Odd x ∧ Odd y)

/-- The remainder on division by `2`, as a map to `{0, 1}`. -/
def remainder (x : ℤ) : ({0, 1} : Set ℤ) := ⟨x % 2, Int.emod_two_eq_zero_or_one x⟩

/-- `x ↦ (-1) ^ x`, as a map to `{1, -1}`. The power, also for negative `x`, is formed in the group
of units of `ℤ`. -/
def sign (x : ℤ) : ({1, -1} : Set ℤ) :=
  ⟨(((-1 : ℤˣ) ^ x : ℤˣ) : ℤ), by rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ x) with h | h <;> simp [h]⟩

theorem sign_even {x : ℤ} (h : Even x) : sign x = ⟨1, by simp⟩ :=
  Subtype.ext (by simp [sign, h.neg_one_zpow])

theorem sign_odd {x : ℤ} (h : Odd x) : sign x = ⟨-1, by simp⟩ :=
  Subtype.ext (by simp [sign, h.neg_one_zpow])

theorem remainder_works : DoesWork parity remainder := by
  constructor
  · rintro ⟨_, rfl | rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  · intro x y
    refine Subtype.ext_iff.trans ?_
    change x % 2 = y % 2 ↔ _
    unfold parity
    simp only [Int.even_iff, Int.odd_iff]
    omega

theorem sign_works : DoesWork parity sign := by
  constructor
  · rintro ⟨_, rfl | rfl⟩
    · exact ⟨0, sign_even (by decide)⟩
    · exact ⟨1, sign_odd (by decide)⟩
  · intro x y
    unfold parity
    rcases Int.even_or_odd x with hx | hx <;> rcases Int.even_or_odd y with hy | hy
    · simp [sign_even hx, sign_even hy, hx, hy]
    · simp [sign_even hx, sign_odd hy, Int.not_even_iff_odd.2 hy, Int.not_odd_iff_even.2 hx]
    · simp [sign_odd hx, sign_even hy, Int.not_even_iff_odd.2 hx, Int.not_odd_iff_even.2 hy]
    · simp [sign_odd hx, sign_odd hy, hx, hy]

/-- The claim `m4`. -/
theorem certificate :
    -- the universal property
    (∀ (X : Type u) (Q : Type v) (r : X → X → Prop) (q : X → Q), Equivalence r → Surjective q →
      (∀ x y, q x = q y ↔ r x y) → ∀ Y : Type w,
        ∃ c : (Q → Y) → {f : X → Y // ∀ x y, r x y → f x = f y},
          (∀ g, (c g).val = g ∘ q) ∧ Bijective c) ∧
    -- "both even or both odd" is an equivalence relation, and both maps do the work for it
    Equivalence parity ∧
    ((∀ x, (remainder x).val = x % 2) ∧ Surjective remainder ∧
      ∀ x y, remainder x = remainder y ↔ parity x y) ∧
    ((∀ x, (sign x).val = (((-1 : ℤˣ) ^ x : ℤˣ) : ℤ)) ∧ Surjective sign ∧
      ∀ x y, sign x = sign y ↔ parity x y) ∧
    -- exactly one map translates the first into the second; it is a bijection, `0 ↦ 1`, `1 ↦ -1`
    ∃ g : ({0, 1} : Set ℤ) → ({1, -1} : Set ℤ), g ∘ remainder = sign ∧
      (∀ g', g' ∘ remainder = sign → g' = g) ∧ Bijective g ∧
      (g ⟨0, by simp⟩).val = 1 ∧ (g ⟨1, by simp⟩).val = -1 := by
  have R := remainder_works
  have S := sign_works
  refine ⟨fun X Q r q _ sur eq Y => ⟨compose ⟨sur, eq⟩ Y, fun _ => rfl, compose_bijective _ Y⟩,
    ⟨fun x => (R.2 x x).1 rfl, fun h => (R.2 _ _).1 ((R.2 _ _).2 h).symm,
      fun h k => (R.2 _ _).1 (((R.2 _ _).2 h).trans ((R.2 _ _).2 k))⟩,
    ⟨fun _ => rfl, R⟩, ⟨fun _ => rfl, S⟩, ?_⟩
  obtain ⟨g, hg⟩ := (compose_bijective R _).2 ⟨sign, fun x y h => (S.2 x y).2 h⟩
  have hg : g ∘ remainder = sign := congrArg Subtype.val hg
  have val : ∀ x, g (remainder x) = sign x := congrFun hg
  refine ⟨g, hg, fun g' h' => R.1.injective_comp_right (h'.trans hg.symm), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro o o' e
    obtain ⟨x, rfl⟩ := R.1 o
    obtain ⟨y, rfl⟩ := R.1 o'
    rw [val, val] at e
    exact (R.2 x y).2 ((S.2 x y).1 e)
  · intro o
    obtain ⟨x, rfl⟩ := S.1 o
    exact ⟨remainder x, val x⟩
  · exact congrArg Subtype.val ((val 0).trans (sign_even (by decide)))
  · exact congrArg Subtype.val ((val 1).trans (sign_odd (by decide)))

end Arche.Developments.WhatAMapForgets.Claim4

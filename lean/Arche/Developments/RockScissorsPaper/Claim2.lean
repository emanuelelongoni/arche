import Arche.Lessons.First.W2Laws.Follows
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.RockScissorsPaper.Claim2

/-!
Certificate for the claim `m2` of `dev.alg.laws.derivation.rock-scissors-paper`, "What is a
derivation?" and the pause on `x ∨ y`.

The terms, the set `E` of the two laws, the predicate `Step E` (one part of a term is exchanged by a
law of `E` with terms inserted, in either direction) and `Derives E` are those of the certificate of
`alg.laws.eg-derivation`.
-/

open Arche.Lessons.First.W2Laws.Derivation
open Arche.Lessons.First.W2Laws.Follows.Absorption

universe u

/-- The two laws `x ∧ (x ∨ y) = x` and `x ∨ (x ∧ y) = x` for two operations on a set. -/
def Laws {A : Type u} (and or : A → A → A) : Prop :=
  (∀ x y, and x (or x y) = x) ∧ ∀ x y, or x (and x y) = x

/-- The claim `m2`. -/
theorem certificate :
    -- in every algebra with the two laws: the first law with `x` for `y`, from right to left, then the
    -- second law with `x ∨ x` for `y`; so `x ∨ x = x`
    (∀ (A : Type u) (and or : A → A → A), Laws and or → ∀ x,
      x = and x (or x x) ∧ or x x = or x (and x (or x x)) ∧ or x (and x (or x x)) = x ∧
        or x x = x) ∧
    -- the same two steps with written terms, which are a derivation
    (Step E (join x x) (join x (meet x (join x x))) ∧ Step E (join x (meet x (join x x))) x ∧
      Derives E (join x x) x) ∧
    -- on every set with two elements the two operations that return the first argument satisfy both
    -- laws; `x ∨ y = y ∨ x` says `x = y`, so it fails
    (∀ A : Type u, Nat.card A = 2 → ∀ and or : A → A → A, (∀ x y, and x y = x) →
      (∀ x y, or x y = x) →
        Laws and or ∧ (∀ x y, or x y = or y x ↔ x = y) ∧ ¬ ∀ x y, or x y = or y x) ∧
    -- so `x ∨ y ≈ y ∨ x` cannot be derived
    ¬ Derives E (join x y) (join y x) := by
  refine ⟨fun A and or h x => ?_, eg_derivation.1, fun A hA and or h1 h2 => ?_, eg_derivation.2.2⟩
  · have first : x = and x (or x x) := (h.1 x x).symm
    have second : or x (and x (or x x)) = x := h.2 x (or x x)
    have step : or x x = or x (and x (or x x)) := congrArg (or x) first
    exact ⟨first, step, second, step.trans second⟩
  · have key : ∀ x y, or x y = or y x ↔ x = y := fun x y => by rw [h2, h2]
    refine ⟨⟨fun x y => h1 _ _, fun x y => h2 _ _⟩, key, fun h => ?_⟩
    obtain ⟨a, b, hab, -⟩ := Nat.card_eq_two_iff.1 hA
    exact hab ((key a b).1 (h a b))

end Arche.Developments.RockScissorsPaper.Claim2

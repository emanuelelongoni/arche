import Arche.Lessons.First.W1Maps.Families
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Arche.Developments.KnownInPieces.Claim4

/-!
Certificate for the claim `m4` of `dev.set.maps.by-parts.known-in-pieces`: maps from the empty set
and to it, and the empty family. `IsEmpty E` says that `E` has no element.
-/

open Arche.Lessons.First.W1Maps.Families

universe u v w

/-- No value has to be chosen. -/
theorem from_empty (E : Type u) (C : Type v) [IsEmpty E] : ∃! _f : E → C, True :=
  ⟨fun x => isEmptyElim x, trivial, fun _ _ => funext fun x => isEmptyElim x⟩

/-- An element of `B` needs a value, and there is none. -/
theorem to_empty (B : Type u) (E : Type v) [IsEmpty E] (h : Nonempty B) : IsEmpty (B → E) :=
  ⟨fun f => h.elim fun b => isEmptyElim (f b)⟩

/-- The claim `m4`. -/
theorem certificate :
    -- exactly one map from the empty set to `C`, for every `C`, and so also for the empty one
    (∀ (E : Type u) (C : Type v), IsEmpty E → ∃! _f : E → C, True) ∧
    -- no map from a non-empty set to the empty set
    (∀ (B : Type u) (E : Type v), Nonempty B → IsEmpty E → IsEmpty (B → E)) ∧
    -- the numbers of these maps
    (∀ (E : Type u) (C : Type v), IsEmpty E → Nat.card (E → C) = 1) ∧
    (∀ (B : Type u) (E : Type v), Nonempty B → IsEmpty E → Nat.card (B → E) = 0) ∧
    -- in numbers
    (∀ c : ℕ, c ^ 0 = 1) ∧ (0 : ℕ) ^ 0 = 1 ∧ (∀ b : ℕ, 1 ≤ b → 0 ^ b = 0) ∧
    -- the empty family
    ∀ (I : Type u) (X : I → Type v), IsEmpty I →
      IsEmpty (Σ i, X i) ∧ (∃! _x : ∀ i, X i, True) ∧
      ∀ S : Type w, (∃! _m : S → ∀ i, X i, True) ∧ ∃! _m : (Σ i, X i) → S, True := by
  refine ⟨fun E C _ => from_empty E C, fun B E h _ => to_empty B E h, fun E C _ => ?_,
    fun B E h _ => ?_, pow_zero, rfl, fun b hb => zero_pow (Nat.one_le_iff_ne_zero.1 hb),
    fun I X _ => ?_⟩
  · obtain ⟨f, _, hf⟩ := from_empty E C
    exact Nat.card_eq_one_iff_exists.2 ⟨f, fun g => hf g trivial⟩
  · have := to_empty B E h
    exact Nat.card_of_isEmpty
  · have h := fun S : Type w => empty_index X S
    exact ⟨(h PUnit).2.1, (h PUnit).1, fun S => (h S).2.2⟩

end Arche.Developments.KnownInPieces.Claim4

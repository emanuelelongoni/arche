import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace Arche.Developments.ThroughAndBack.Claim4

/-!
Certificate for the claim `m4` of `dev.cat.natural.preserves.through-and-back`, stated at "The other
direction is not true". `Multiplicative A` is the additive group `A`, written as an object of the category
of groups.
-/

open CategoryTheory

/-- `ℤ/4`. -/
abbrev Four : GrpCat := GrpCat.of (Multiplicative (ZMod 4))

/-- `ℤ/2 × ℤ/2`. -/
abbrev TwoTwo : GrpCat := GrpCat.of (Multiplicative (ZMod 2 × ZMod 2))

/-- Claim `m4`. In the first group the element `1` comes to `0` after four steps and not before, in the
second each element is its own inverse. They are not isomorphic, and the functor from groups to sets sends
them to isomorphic sets. -/
theorem certificate :
    ((∀ n : ℕ, 0 < n → n < 4 → (n : ZMod 4) ≠ 0) ∧ ((4 : ℕ) : ZMod 4) = 0) ∧
    (∀ x : ZMod 2 × ZMod 2, x + x = 0) ∧
    ¬ Nonempty (ZMod 4 ≃+ ZMod 2 × ZMod 2) ∧ ¬ Nonempty (Four ≅ TwoTwo) ∧
    Nonempty ((forget GrpCat).obj Four ≅ (forget GrpCat).obj TwoTwo) := by
  have no : ¬ Nonempty (ZMod 4 ≃+ ZMod 2 × ZMod 2) := by
    rintro ⟨e⟩
    have two : ∀ x : ZMod 2 × ZMod 2, x + x = 0 := by decide
    have h : e (1 + 1) = e 0 := by rw [map_add, two, map_zero]
    exact absurd (e.injective h) (by decide)
  refine ⟨⟨?_, by decide⟩, by decide, no, ?_, ?_⟩
  · intro n h0 h4
    interval_cases n <;> decide
  · rintro ⟨i⟩
    exact no ⟨AddEquiv.toMultiplicative.symm i.groupIsoToMulEquiv⟩
  · have c : Fintype.card (ZMod 4) = Fintype.card (ZMod 2 × ZMod 2) := by decide
    exact ⟨(Fintype.equivOfCardEq c).toIso⟩

end Arche.Developments.ThroughAndBack.Claim4

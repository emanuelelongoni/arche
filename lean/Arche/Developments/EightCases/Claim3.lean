import Arche.Lessons.First.W2Structures.Pieces

set_option autoImplicit false

namespace Arche.Developments.EightCases.Claim3
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.OneClass Arche.Lessons.First.W2Structures.Subdirect
open Arche.Lessons.First.W2Structures.IrreducibleGroups Arche.Lessons.First.W2Structures.Clock
open Arche.Lessons.First.W2Structures.Pieces

/-!
Certificate for the claim `m3` of `dev.alg.structures.distributive.eight-cases`, stated in the section
"A pair that always goes first".

`abAlg (ZMod n)` is the group `Z/n` as an algebra with the operations 0, change of sign and
addition, `eqCong` is equality as a congruence, and `α ≤ β` means that `β` relates all pairs that
`α` relates. "Same modulo d" is said with the numbers `0, ..., n - 1` that stand for the hours.
-/

/-- Whoever glues `x` and `y` glues 0 and `y - x`, and twice this as well. -/
lemma glue_zero {n : ℕ} (γ : Cong (abAlg (ZMod n))) {x y : ZMod n} (h : γ.rel x y) :
    γ.rel (0 : ZMod n) (y - x : ZMod n) ∧ γ.rel (0 : ZMod n) (2 * (y - x) : ZMod n) := by
  have h1 : γ.rel (0 : ZMod n) (y - x : ZMod n) :=
    γ.equiv.symm ((ab_rel_iff γ y x).mp (γ.equiv.symm h))
  have h2 := ab_add γ h1 h1
  rw [add_zero, ← two_mul] at h2
  exact ⟨h1, h2⟩

/-- The argument of the page: one of `y - x` and twice `y - x` is 2. -/
lemma zero_two (γ : Cong (abAlg (ZMod 4))) (h : γ ≠ eqCong _) :
    γ.rel (0 : ZMod 4) (2 : ZMod 4) := by
  have : ∃ x y : ZMod 4, γ.rel x y ∧ x ≠ y := by
    by_contra k
    push Not at k
    exact h ((eq_eqCong_iff γ).mpr k)
  obtain ⟨x, y, r, ne⟩ := this
  obtain ⟨h1, h2⟩ := glue_zero γ r
  rcases (by decide : ∀ x y : ZMod 4, x ≠ y → y - x = 2 ∨ 2 * (y - x) = 2) x y ne with e | e
  · rwa [e] at h1
  · rwa [e] at h2

lemma same_four : ∀ a b : ZMod 4, (∃ c, a - b = 2 * c) ↔ a.val % 2 = b.val % 2 := by decide
lemma same_six_three : ∀ a b : ZMod 6, (∃ c, a - b = 3 * c) ↔ a.val % 3 = b.val % 3 := by decide
lemma same_six_two : ∀ a b : ZMod 6, (∃ c, a - b = 2 * c) ↔ a.val % 2 = b.val % 2 := by decide

/-- The claim `m3`. -/
theorem certificate :
    -- if a congruence on `Z/4` relates two different `x` and `y`, it relates 0 with `y - x` and with
    -- twice `y - x`, and one of the two is 2
    ((∀ γ : Cong (abAlg (ZMod 4)), ∀ x y : ZMod 4, γ.rel x y → x ≠ y →
        γ.rel (0 : ZMod 4) (y - x : ZMod 4) ∧ γ.rel (0 : ZMod 4) (2 * (y - x) : ZMod 4) ∧
          (y - x = 2 ∨ 2 * (y - x) = 2)) ∧
      -- so every congruence other than equality relates 0 and 2
      (∀ γ : Cong (abAlg (ZMod 4)), γ ≠ eqCong _ → γ.rel (0 : ZMod 4) (2 : ZMod 4)) ∧
      -- "same modulo 2" is a congruence other than equality, and the least of these
      ∃ μ : Cong (abAlg (ZMod 4)), (∀ a b : ZMod 4, μ.rel a b ↔ a.val % 2 = b.val % 2) ∧
        μ ≠ eqCong _ ∧ ∀ γ : Cong (abAlg (ZMod 4)), γ ≠ eqCong _ → μ ≤ γ) ∧
    -- on `Z/6` "same modulo 3" and "same modulo 2" are congruences, neither is equality, and their
    -- intersection is equality
    (∃ α β : Cong (abAlg (ZMod 6)),
      (∀ a b : ZMod 6, α.rel a b ↔ a.val % 3 = b.val % 3) ∧
      (∀ a b : ZMod 6, β.rel a b ↔ a.val % 2 = b.val % 2) ∧
      α ≠ eqCong _ ∧ β ≠ eqCong _ ∧ ∀ a b : ZMod 6, (α.rel a b ∧ β.rel a b) ↔ a = b) ∧
    -- so the first group is subdirectly irreducible and the second is not
    Irreducible (abAlg (ZMod 4)) ∧ ¬ Irreducible (abAlg (ZMod 6)) := by
  refine ⟨⟨fun γ x y r ne => ⟨(glue_zero γ r).1, (glue_zero γ r).2, ?_⟩, zero_two,
    diff (2 : ZMod 4), same_four, two_ne, two_least⟩,
    ⟨diff (3 : ZMod 6), diff (2 : ZMod 6), same_six_three, same_six_two, three_six_ne, two_six_ne,
      fun a b => ?_⟩, (irreducible_iff_least _).mpr ⟨_, two_ne, two_least⟩,
    not_irreducible_of_pair six_inter three_six_ne two_six_ne⟩
  · revert x y
    intro x y _
    exact (by decide : ∀ x y : ZMod 4, x ≠ y → y - x = 2 ∨ 2 * (y - x) = 2) x y
  · refine (and_congr (same_six_three a b) (same_six_two a b)).trans ?_
    revert a b; decide

end Arche.Developments.EightCases.Claim3

import Arche.Lessons.First.W2Structures.Clock

set_option autoImplicit false

namespace Arche.Developments.WhatOneMayForget.Claim2

/-!
Certificate for the claim `m2` of `dev.alg.structures.quotient.what-one-may-forget`, stated in the
section "One place at a time".

The clock is `ZMod 12` as an algebra with the keys `+`, change of sign and `0` (`abAlg`). A
congruence `Cong` is an equivalence relation that respects every key, and `cl α a` is the class of
`a`. All this and the four heaps are taken from the lesson on the atom `alg.structures.eg-clock`.
-/

open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.IrreducibleGroups Arche.Lessons.First.W2Structures.Clock

/-- The claim `m2`. -/
theorem certificate :
    -- "the difference is a multiple of 4" is a congruence for `+`, change of sign and 0
    (∃ α : Cong (abAlg (ZMod 12)), (∀ a b : ZMod 12, α.rel a b ↔ ∃ k, a - b = 4 * k) ∧
      -- its classes are these four, and each has three elements
      {S : Set (ZMod 12) | ∃ a, S = cl α a} = {{0, 4, 8}, {1, 5, 9}, {2, 6, 10}, {3, 7, 11}} ∧
      {S : Set (ZMod 12) | ∃ a, S = cl α a}.ncard = 4 ∧ (∀ a, (cl α a).ncard = 3) ∧
      -- the step of the page: adding the same hour to both leaves the difference as it was
      ∀ a a' b : ZMod 12, (a + b) - (a' + b) = a - a' ∧ (b + a) - (b + a') = a - a') ∧
    -- morning and afternoon: an equivalence relation with two classes of six elements ...
    ∃ r : Setoid (ZMod 12),
      {S : Set (ZMod 12) | ∃ a, S = {b | r a b}} = {{0, 1, 2, 3, 4, 5}, {6, 7, 8, 9, 10, 11}} ∧
      (∀ a, {b | r a b}.ncard = 6) ∧
      -- ... which does not respect addition
      r 1 4 ∧ (1 + 4 : ZMod 12) = 5 ∧ (4 + 4 : ZMod 12) = 8 ∧ ¬ r (1 + 4) (4 + 4) ∧
      (¬ ∀ a a' b b' : ZMod 12, r a a' → r b b' → r (a + b) (a' + b')) ∧
      -- so the classes cannot be added such that `[a] + [b] = [a + b]`
      ¬ ∃ add : Quotient r → Quotient r → Quotient r, ∀ a b : ZMod 12,
        add (Quotient.mk r a) (Quotient.mk r b) = Quotient.mk r (a + b) := by
  obtain ⟨⟨⟨h0, h1, h2, h3⟩, hall, -⟩, -, ⟨-, -, h3e⟩, m0, m6, -⟩ := eg_clock
  have hS : {S : Set (ZMod 12) | ∃ a, S = cl (diff (4 : ZMod 12)) a} =
      {{0, 4, 8}, {1, 5, 9}, {2, 6, 10}, {3, 7, 11}} := by
    ext S
    constructor
    · rintro ⟨a, rfl⟩
      exact hall a
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨0, h0.symm⟩, ⟨1, h1.symm⟩, ⟨2, h2.symm⟩, ⟨3, h3.symm⟩]
  refine ⟨⟨diff 4, fun _ _ => Iff.rfl, hS, ?_, h3e,
    fun a a' b => ⟨add_sub_add_right_eq_sub a a' b, add_sub_add_left_eq_sub a a' b⟩⟩, ?_⟩
  · -- the four sets are different: only the first has 0, only the second has 1, and so on
    have e : ({{0, 4, 8}, {1, 5, 9}, {2, 6, 10}, {3, 7, 11}} : Set (Set (ZMod 12))) =
        (fun s : Finset (ZMod 12) => (s : Set (ZMod 12))) ''
          (({{0, 4, 8}, {1, 5, 9}, {2, 6, 10}, {3, 7, 11}} : Finset (Finset (ZMod 12))) :
            Set (Finset (ZMod 12))) := by
      simp [Set.image_insert_eq]
    rw [hS, e, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
    decide
  · let r : Setoid (ZMod 12) := half
    have m0' : {b | r 0 b} = {0, 1, 2, 3, 4, 5} := m0
    have m6' : {b | r 6 b} = {6, 7, 8, 9, 10, 11} := m6
    have r14 : r 1 4 := by change ((1 : ZMod 12).val < 6 ↔ (4 : ZMod 12).val < 6); decide
    have r58 : ¬ r (1 + 4) (4 + 4) := by
      change ¬ ((1 + 4 : ZMod 12).val < 6 ↔ (4 + 4 : ZMod 12).val < 6); decide
    have two (a : ZMod 12) : {b | r a b} = {0, 1, 2, 3, 4, 5} ∨
        {b | r a b} = {6, 7, 8, 9, 10, 11} := by
      have h : r 0 a ∨ r 6 a := by
        change ((0 : ZMod 12).val < 6 ↔ a.val < 6) ∨ ((6 : ZMod 12).val < 6 ↔ a.val < 6)
        revert a; decide
      refine h.imp (fun h => ?_) fun h => ?_
      · rw [← m0']; exact Set.ext fun b => ⟨r.trans h, r.trans (r.symm h)⟩
      · rw [← m6']; exact Set.ext fun b => ⟨r.trans h, r.trans (r.symm h)⟩
    refine ⟨r, ?_, fun a => ?_, r14, by decide, by decide, r58,
      fun h => r58 (h _ _ _ _ r14 (r.refl 4)), ?_⟩
    · ext S
      constructor
      · rintro ⟨a, rfl⟩
        exact two a
      · rintro (rfl | rfl)
        exacts [⟨0, m0'.symm⟩, ⟨6, m6'.symm⟩]
    · rcases two a with h | h <;> rw [h]
      · rw [show ({0, 1, 2, 3, 4, 5} : Set (ZMod 12)) =
          (({0, 1, 2, 3, 4, 5} : Finset (ZMod 12)) : Set (ZMod 12)) by simp, Set.ncard_coe_finset]
        decide
      · rw [show ({6, 7, 8, 9, 10, 11} : Set (ZMod 12)) =
          (({6, 7, 8, 9, 10, 11} : Finset (ZMod 12)) : Set (ZMod 12)) by simp,
          Set.ncard_coe_finset]
        decide
    · rintro ⟨add, h⟩
      apply r58
      apply Quotient.exact (s := r)
      rw [← h, ← h, Quotient.sound (s := r) r14]

end Arche.Developments.WhatOneMayForget.Claim2

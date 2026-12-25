import Arche.Lessons.First.W2Structures.Clock

set_option autoImplicit false

namespace Arche.Developments.OnceForAll.Claim4
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Isomorphisms
open Arche.Lessons.First.W2Structures.IrreducibleGroups Arche.Lessons.First.W2Structures.Clock

/-!
Certificate for the claim `m4` of `dev.alg.structures.first.once-for-all`, stated for the clock in the
section "A part, seen through the heaps". `abAlg (ZMod n)` is the group `ℤ/n` with the keys `0`,
change of sign and `+`. `restrict α B` is the relation `α` between elements of `B`, and `enlarge α B`
is the union `B^α` of all classes that `B` touches.
-/

/-- The claim `m4`. -/
theorem certificate :
    ∃ (α : Cong (abAlg (ZMod 12))) (B : Subalg (abAlg (ZMod 12))),
      -- `α` is "same modulo 3", and `B` consists of the even hours
      (∀ a b : ZMod 12, α.rel a b ↔ a.val % 3 = b.val % 3) ∧
      (∀ a : ZMod 12, a ∈ B.set ↔ Even a.val) ∧
      -- every class of `α` contains even hours, so the touched classes make up the whole clock
      (∀ a : ZMod 12, ∃ b ∈ B.set, α.rel a b) ∧ (enlarge α B).set = Set.univ ∧
      -- the classes inside `B`
      (∀ S : Set (ZMod 12), (∃ b ∈ B.set, S = {c : ZMod 12 | c ∈ B.set ∧ α.rel b c}) ↔
        S = {0, 6} ∨ S = {4, 10} ∨ S = {2, 8}) ∧
      -- both quotients are isomorphic to `ℤ/3`: an hour goes to its remainder
      (∃ F : Hom α.quotient (abAlg (ZMod 3)), Function.Bijective F ∧
        ∀ a : ZMod 12, F (α.proj a) = (a.val : ZMod 3)) ∧
      ∃ F : Hom (restrict α B).quotient (abAlg (ZMod 3)), Function.Bijective F ∧
        ∀ b : B.alg, F ((restrict α B).proj b) = ((show ZMod 12 from b.1).val : ZMod 3) := by
  obtain ⟨E, hE, eE⟩ := quotient_iso _ three_ker
  obtain ⟨S, hS, eS⟩ := second_full _ _ enlarge_evens
  have val : ∀ a : ZMod 12, rem (show 3 ∣ 12 by decide) a = (a.val : ZMod 3) := by
    change ∀ a : ZMod 12, ZMod.castHom (show 3 ∣ 12 by decide) (ZMod 3) a = (a.val : ZMod 3)
    decide
  have touch : ∀ a : ZMod 12, ∃ b ∈ evens.set, (diff (3 : ZMod 12)).rel a b := fun a =>
    (enlarge_evens ▸ Set.mem_univ a : a ∈ (enlarge (diff (3 : ZMod 12)) evens).set)
  -- the class of `b` inside `B`, for the six even hours
  have cls : ∀ b : ZMod 12, (b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 ∨ b = 10) →
      (b = 0 ∨ b = 6) ∧ (∀ c : ZMod 12, ((c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 8 ∨ c = 10) ∧
        ∃ d, b - c = 3 * d) ↔ c = 0 ∨ c = 6) ∨
      (b = 4 ∨ b = 10) ∧ (∀ c : ZMod 12, ((c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 8 ∨ c = 10) ∧
        ∃ d, b - c = 3 * d) ↔ c = 4 ∨ c = 10) ∨
      (b = 2 ∨ b = 8) ∧ (∀ c : ZMod 12, ((c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 8 ∨ c = 10) ∧
        ∃ d, b - c = 3 * d) ↔ c = 2 ∨ c = 8) := by decide
  refine ⟨diff (3 : ZMod 12), evens, ?_, ?_, touch, enlarge_evens, fun T => ⟨?_, ?_⟩,
    ⟨E, hE, fun a => (eE a).trans (val a)⟩, E.comp S, hE.comp hS, fun b => ?_⟩
  · change ∀ a b : ZMod 12, (∃ c, a - b = 3 * c) ↔ a.val % 3 = b.val % 3
    decide
  · change ∀ a : ZMod 12, (a = 0 ∨ a = 2 ∨ a = 4 ∨ a = 6 ∨ a = 8 ∨ a = 10) ↔ Even a.val
    decide
  · rintro ⟨b, hb, rfl⟩
    rcases cls b hb with h | h | h
    · exact Or.inl (Set.ext h.2)
    · exact Or.inr (Or.inl (Set.ext h.2))
    · exact Or.inr (Or.inr (Set.ext h.2))
  · rintro (rfl | rfl | rfl)
    · refine ⟨(0 : ZMod 12), Or.inl rfl, Set.ext fun c => ?_⟩
      change (c = 0 ∨ c = 6) ↔ (c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 8 ∨ c = 10) ∧
        ∃ d, 0 - c = 3 * d
      revert c; decide
    · refine ⟨(4 : ZMod 12), Or.inr (Or.inr (Or.inl rfl)), Set.ext fun c => ?_⟩
      change (c = 4 ∨ c = 10) ↔ (c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 8 ∨ c = 10) ∧
        ∃ d, 4 - c = 3 * d
      revert c; decide
    · refine ⟨(2 : ZMod 12), Or.inr (Or.inl rfl), Set.ext fun c => ?_⟩
      change (c = 2 ∨ c = 8) ↔ (c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 ∨ c = 8 ∨ c = 10) ∧
        ∃ d, 2 - c = 3 * d
      revert c; decide
  · exact ((congrArg E (eS b)).trans (eE b.1)).trans (val b.1)

end Arche.Developments.OnceForAll.Claim4

import Arche.Lessons.Descriptions

set_option autoImplicit false

namespace Arche.Developments.TwoWaysNotBald.Claim1

/-!
Certificate for the claim `m1` of `dev.phil.absent.denial.two-ways-not-bald`: the table of the four
worlds in the section "Where the not goes".

The people of a world are the elements of a type `M`; `King` and `Bald` are properties of them. The
sentence and its two denials are `The King Bald`, `Narrow King Bald` and `Wide King Bald` of
`Arche.Lessons.Descriptions`.
-/

open Arche.Lessons.Descriptions

/-- The claim `m1`. The four rows hold in every world of their kind, with finitely many people or
not, and worlds of the four kinds exist already among two people. -/
theorem certificate :
    (∀ (M : Type*) (King Bald : M → Prop),
      -- no king: false, false, true
      ((∀ x, ¬ King x) → ¬ The King Bald ∧ ¬ Narrow King Bald ∧ Wide King Bald) ∧
      -- exactly one king, who is bald: true, false, false
      (∀ k, (∀ x, King x ↔ x = k) → Bald k →
        The King Bald ∧ ¬ Narrow King Bald ∧ ¬ Wide King Bald) ∧
      -- exactly one king, who is not bald: false, true, true
      (∀ k, (∀ x, King x ↔ x = k) → ¬ Bald k →
        ¬ The King Bald ∧ Narrow King Bald ∧ Wide King Bald) ∧
      -- exactly two kings, both bald: false, false, true, although every king is bald
      (∀ k l, k ≠ l → (∀ x, King x ↔ x = k ∨ x = l) → Bald k → Bald l →
        (¬ The King Bald ∧ ¬ Narrow King Bald ∧ Wide King Bald) ∧ ∀ x, King x → Bald x) ∧
      -- in each world exactly one of the sentence and its wide denial is true
      ((The King Bald ∨ Wide King Bald) ∧ ¬ (The King Bald ∧ Wide King Bald))) ∧
    -- the four kinds of worlds exist
    (∃ King : Fin 2 → Prop, ∀ x, ¬ King x) ∧
    (∃ (King Bald : Fin 2 → Prop) (k : Fin 2), (∀ x, King x ↔ x = k) ∧ Bald k) ∧
    (∃ (King Bald : Fin 2 → Prop) (k : Fin 2), (∀ x, King x ↔ x = k) ∧ ¬ Bald k) ∧
    ∃ (King Bald : Fin 2 → Prop) (k l : Fin 2),
      k ≠ l ∧ (∀ x, King x ↔ x = k ∨ x = l) ∧ Bald k ∧ Bald l := by
  refine ⟨fun M King Bald => ?_, ⟨fun _ => False, fun _ => id⟩,
    ⟨fun x => x = 0, fun _ => True, 0, fun _ => Iff.rfl, trivial⟩,
    ⟨fun x => x = 0, fun _ => False, 0, fun _ => Iff.rfl, id⟩,
    ⟨fun x => x = 0 ∨ x = 1, fun _ => True, 0, 1, by decide, fun _ => Iff.rfl, trivial, trivial⟩⟩
  obtain ⟨-, -, hb, hc, -, -⟩ := denials King Bald
  refine ⟨fun h => hc (fun ⟨x, hx, _⟩ => h x hx) Bald, fun k hk hB => ?_, fun k hk hB => ?_,
    fun k l hkl h hk hl => ⟨hc (not_exactlyOne_of_two ((h k).2 (.inl rfl)) ((h l).2 (.inr rfl)) hkl)
      Bald, fun x hx => ?_⟩, hb⟩
  · have hS := (the_iff_of_only ((hk k).2 rfl) (fun y => (hk y).1) Bald).2 hB
    exact ⟨hS, fun hN => (narrow_iff_of_only ((hk k).2 rfl) (fun y => (hk y).1) Bald).1 hN hB,
      fun hW => hW hS⟩
  · have hS := fun h => hB ((the_iff_of_only ((hk k).2 rfl) (fun y => (hk y).1) Bald).1 h)
    exact ⟨hS, (narrow_iff_of_only ((hk k).2 rfl) (fun y => (hk y).1) Bald).2 hB, hS⟩
  · rcases (h x).1 hx with rfl | rfl
    · exact hk
    · exact hl

end Arche.Developments.TwoWaysNotBald.Claim1

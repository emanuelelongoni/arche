import Arche.Lessons.First.W9Counting.Dividing
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.HowManyChoices.Claim1

/-!
Certificate for the claim `m1` of `dev.comb.tally.multinomial.how-many-choices`, stated in the opening,
in the pause on pairs and in the note "Can the division be repaired?".

The letters `a` and `b` are `0` and `1`. A word of length `k` is a map `Fin k → Fin 2`. A selection with
repetition is a map `m : Fin 2 → ℕ` with sum `k`, where `m i` says how often `i` is taken; `select w` is
the selection to which the word `w` belongs. `w ∘ s` is the word `w` with its places exchanged by `s`.
-/

open Finset Arche.Lessons.First.W9Counting.Dividing

/-- The pairs `i < j` of numbers from `1, 2, 3`. -/
def pairs : Finset (ℕ × ℕ) := {p ∈ Icc 1 3 ×ˢ Icc 1 3 | p.1 < p.2}

/-- The claim `m1`. -/
theorem certificate :
    -- 4 words of length 2, 3 selections with repetition; 8 words of length 3
    (Nat.card (Fin 2 → Fin 2) = 4 ∧ Nat.card (Selection 2 2) = 3 ∧
      Nat.card (Fin 3 → Fin 2) = 8) ∧
    -- 8/6 is not a whole number
    (¬ ∃ z : ℤ, (z : ℚ) = 8 / 6) ∧
    -- `aa` goes to "`a` twice", `ab` and `ba` to "one of each", `bb` to "`b` twice"; there are no
    -- other selections, and the fibres have the sizes 1, 2, 1
    ((select ![0, 0] = twiceA ∧ select ![0, 1] = onceEach ∧
        select ![1, 0] = onceEach ∧ select ![1, 1] = twiceB) ∧
      (∀ m : Selection 2 2, m = twiceA ∨ m = onceEach ∨ m = twiceB) ∧
      Nat.card {w : Fin 2 → Fin 2 // select w = twiceA} = 1 ∧
      Nat.card {w : Fin 2 → Fin 2 // select w = onceEach} = 2 ∧
      Nat.card {w : Fin 2 → Fin 2 // select w = twiceB} = 1) ∧
    -- from ten people, 45 teams of two
    (∀ (X : Type*) [Finite X], Nat.card X = 10 → Nat.card {s : Finset X // #s = 2} = 45) ∧
    (10 * 9 / 2 : ℚ) = 45 ∧
    -- the identity leaves all 4 words of length 2 unchanged
    ((∀ w : Fin 2 → Fin 2, w ∘ (Equiv.refl (Fin 2)) = w) ∧
      Nat.card {w : Fin 2 → Fin 2 // w ∘ (Equiv.refl (Fin 2)) = w} = 4) ∧
    -- the exchange of the two places leaves exactly `aa` and `bb` unchanged
    ((∀ w : Fin 2 → Fin 2, w ∘ Equiv.swap 0 1 = w ↔ w = ![0, 0] ∨ w = ![1, 1]) ∧
      Nat.card {w : Fin 2 → Fin 2 // w ∘ Equiv.swap 0 1 = w} = 2) ∧
    ((4 + 2) / 2 : ℚ) = 3 ∧
    -- pairs `i < j` from 1, 2, 3, by the value of `i`
    (#{p ∈ pairs | p.1 = 1} = 2 ∧ #{p ∈ pairs | p.1 = 2} = 1 ∧ #{p ∈ pairs | p.1 = 3} = 0 ∧
      #pairs = 3) := by
  refine ⟨⟨by simp, card_selections_two, by simp⟩, ?_, ⟨words_two, three_selections, fibre_sizes⟩,
    fun X _ hX => ?_, by norm_num, ⟨fun _ => rfl, by simp⟩, ⟨by decide, ?_⟩, by norm_num,
    by decide⟩
  · rintro ⟨z, hz⟩
    have h : (6 * z : ℚ) = 8 := by rw [hz]; norm_num
    have : 6 * z = 8 := by exact_mod_cast h
    omega
  · have := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card, Fintype.card_finset_len, ← Nat.card_eq_fintype_card, hX]
    rfl
  · rw [Nat.card_eq_fintype_card]
    decide

end Arche.Developments.HowManyChoices.Claim1

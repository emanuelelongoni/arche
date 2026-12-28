import Mathlib
import Arche.Lessons.CertFour.PermSmall.KleinFour

/-! `A₄` is not simple. -/

set_option autoImplicit false

namespace Arche.Lessons.CertFour.PermSmall.A4NotSimple

open Equiv Equiv.Perm Shared

theorem VA_proper : VA.Normal ∧ VA ≠ ⊥ ∧ VA ≠ ⊤ := by
  refine ⟨⟨fun v hv σ => ?_⟩, fun h => ?_, fun h => ?_⟩
  · rw [mem_VA] at hv ⊢
    exact KleinFour.V_normal.conj_mem v.1 hv σ.1
  · have := card_VA
    rw [h, Subgroup.card_bot] at this
    omega
  · have := card_VA
    rw [h, Subgroup.card_top, card_A4] at this
    omega

theorem not_simple : ¬ IsSimpleGroup (A 4) := fun s =>
  (have := VA_proper.1; s.eq_bot_or_eq_top_of_normal VA).elim VA_proper.2.1 VA_proper.2.2

theorem card_A3 : Nat.card (A 3) = 3 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; rfl

/-- Certifies `grp.permutations.a4-not-simple.proof-v-is-a-proper-normal-subgroup`: `V` is a normal
subgroup of `A₄` other than `{e}` and `A₄`, so the nontrivial group `A₄` is not simple. The second
paragraph of the claim is the remaining part: `A₃` has order `3` and no other subgroups than `{e}`
and itself, and `A₄` is the only one of the groups `Aₙ`, `n ≥ 3`, that is not simple. -/
theorem notSimple :
    (Nontrivial (A 4) ∧ VA.Normal ∧ VA ≠ ⊥ ∧ VA ≠ ⊤ ∧ ¬ IsSimpleGroup (A 4)) ∧
    (Nat.card (A 3) = 3 ∧ ∀ H : Subgroup (A 3), H = ⊥ ∨ H = ⊤) ∧
    ∀ n : ℕ, 3 ≤ n → (IsSimpleGroup (A n) ↔ n ≠ 4) := by
  have p3 : Fact (Nat.card (A 3)).Prime := ⟨by rw [card_A3]; decide⟩
  have three (H : Subgroup (A 3)) : H = ⊥ ∨ H = ⊤ := H.eq_bot_or_eq_top_of_prime_card
  refine ⟨⟨?_, VA_proper.1, VA_proper.2.1, VA_proper.2.2, not_simple⟩, ⟨card_A3, three⟩, ?_⟩
  · exact Finite.one_lt_card_iff_nontrivial.mp (by rw [card_A4]; omega)
  · intro n hn
    refine ⟨fun s e => ?_, fun ne => ?_⟩
    · subst e; exact not_simple s
    · rcases Nat.lt_or_ge n 5 with h | h
      · obtain rfl : n = 3 := by omega
        have : Nontrivial (A 3) :=
          Finite.one_lt_card_iff_nontrivial.mp (by rw [card_A3]; omega)
        exact ⟨fun H _ => three H⟩
      · exact alternatingGroup.isSimpleGroup (by simpa using h)

end Arche.Lessons.CertFour.PermSmall.A4NotSimple

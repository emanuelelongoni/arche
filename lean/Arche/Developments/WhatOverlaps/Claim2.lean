import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Developments.WhatOverlaps.Claim2

open Finset

/-!
Certificate for the claim `m2` of `dev.comb.tally.exactly.what-overlaps`, stated in the section
"Stopping early".
-/

variable {α : Type*} [DecidableEq α]

/-- The switch `c`: take `c` out of `J` if it is there, and put it in if it is not. -/
def switch (c : α) (J : Finset α) : Finset α := if c ∈ J then J.erase c else insert c J

/-- The subsets of `D` with at most `r` elements. -/
def low (D : Finset α) (r : ℕ) : Finset (Finset α) := {J ∈ D.powerset | #J ≤ r}

/-- The subsets of `D` with exactly `r` elements that do not contain `c`. -/
def alone (D : Finset α) (c : α) (r : ℕ) : Finset (Finset α) :=
  {J ∈ D.powerset | #J = r ∧ c ∉ J}

lemma switch_twice (c : α) (J : Finset α) : switch c (switch c J) = J := by
  by_cases h : c ∈ J <;> simp [switch, h]

lemma switch_even (c : α) (J : Finset α) : Even #(switch c J) ↔ ¬ Even #J := by
  by_cases h : c ∈ J
  · have := card_erase_add_one h
    rw [switch, ite_eq_left h, ← this, Nat.even_add_one, not_not]
  · rw [switch, ite_eq_right h, card_insert_of_notMem h, Nat.even_add_one]

lemma switch_low {D : Finset α} {c : α} (hc : c ∈ D) (r : ℕ) {J : Finset α} (hJ : J ∈ low D r) :
    switch c J ∈ low D r ↔ J ∉ alone D c r := by
  simp only [low, alone, mem_filter, mem_powerset] at hJ ⊢
  by_cases h : c ∈ J
  · have := card_erase_add_one h
    simp only [switch, h, ite_true, not_true, and_false, not_false_iff, iff_true]
    exact ⟨(erase_subset _ _).trans hJ.1, by omega⟩
  · simp only [switch, h, ite_false, card_insert_of_notMem h, insert_subset_iff, hc, hJ.1,
      true_and, not_false_iff, and_true]
    omega

lemma card_alone {D : Finset α} {c : α} (hc : c ∈ D) (r : ℕ) :
    #(alone D c r) = (#D - 1).choose r := by
  rw [← card_erase_of_mem hc, ← card_powersetCard]
  congr 1
  ext J
  simp only [alone, mem_filter, mem_powerset, mem_powersetCard, subset_erase]
  tauto

omit [DecidableEq α] in
lemma difference (s : Finset (Finset α)) :
    (#{J ∈ s | Even #J} : ℤ) - #{J ∈ s | Odd #J} = ∑ J ∈ s, (-1 : ℤ) ^ #J := by
  rw [← sum_boole, ← sum_boole, ← sum_sub_distrib]
  refine sum_congr rfl fun J _ => ?_
  rcases Nat.even_or_odd #J with h | h
  · simp [h.neg_one_pow, h, ← Nat.not_even_iff_odd]
  · simp [h.neg_one_pow, h, ← Nat.not_odd_iff_even]

lemma switch_sign (c : α) (J : Finset α) : (-1 : ℤ) ^ #J + (-1) ^ #(switch c J) = 0 := by
  rcases Nat.even_or_odd #J with h | h
  · have : Odd #(switch c J) := by
      rw [← Nat.not_even_iff_odd, switch_even, not_not]
      exact h
    simp [h.neg_one_pow, this.neg_one_pow]
  · have : Even #(switch c J) := (switch_even c J).2 (Nat.not_even_iff_odd.2 h)
    simp [h.neg_one_pow, this.neg_one_pow]

/-- What the switch matches cancels, and the sets that are left alone have the same sign. -/
lemma low_sum {D : Finset α} {c : α} (hc : c ∈ D) (r : ℕ) :
    ∑ J ∈ low D r, (-1 : ℤ) ^ #J = (-1) ^ r * (#D - 1).choose r := by
  have sub : alone D c r ⊆ low D r := by
    intro J hJ
    simp only [low, alone, mem_filter] at hJ ⊢
    exact ⟨hJ.1, hJ.2.1.le⟩
  have rest : ∑ J ∈ low D r \ alone D c r, (-1 : ℤ) ^ #J = 0 := by
    refine sum_involution (fun J _ => switch c J) (fun J _ => switch_sign c J) ?_ ?_
      (fun J _ => switch_twice c J)
    · intro J _ _ e
      have := switch_even c J
      rw [e] at this
      tauto
    · intro J hJ
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hJ
      have h3 := (switch_low hc r h1).2 h2
      refine mem_sdiff.2 ⟨h3, (switch_low hc r h3).1 ?_⟩
      rwa [switch_twice]
  rw [← sum_sdiff sub, rest, zero_add, ← card_alone hc r,
    sum_congr rfl (g := fun _ => (-1 : ℤ) ^ r) fun J hJ => by
      rw [(mem_filter.1 hJ).2.1], sum_const, nsmul_eq_mul, mul_comm]

/-- The same switch, for the sets between `M` and `D`. -/
lemma between {M D : Finset α} (hM : M ⊆ D) :
    ∑ J ∈ D.powerset with M ⊆ J, (-1 : ℤ) ^ (#J - #M) = if M = D then 1 else 0 := by
  split_ifs with e
  · subst e
    have : {J ∈ M.powerset | M ⊆ J} = {M} := by
      ext J
      simp only [mem_filter, mem_powerset, mem_singleton]
      exact ⟨fun h => h.1.antisymm h.2, by rintro rfl; simp⟩
    simp [this]
  · obtain ⟨c, hc, hcM⟩ := exists_of_ssubset (hM.ssubset_of_ne e)
    have stay {J : Finset α} (h : M ⊆ J) : M ⊆ switch c J := by
      unfold switch
      split_ifs
      · exact subset_erase.2 ⟨h, hcM⟩
      · exact h.trans (subset_insert _ _)
    have sign {J : Finset α} (h : M ⊆ J) :
        (-1 : ℤ) ^ (#J - #M) = (-1) ^ #M * (-1) ^ #J := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (card_le_card h)
      rw [ht, Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow]
      simp
    refine sum_involution (fun J _ => switch c J) ?_ ?_ ?_ (fun J _ => switch_twice c J)
    · intro J hJ
      have h := (mem_filter.1 hJ).2
      rw [sign h, sign (stay h), ← mul_add, switch_sign, mul_zero]
    · intro J _ _ e
      have := switch_even c J
      rw [e] at this
      tauto
    · intro J hJ
      simp only [mem_filter, mem_powerset] at hJ ⊢
      refine ⟨?_, stay hJ.2⟩
      unfold switch
      split_ifs
      · exact (erase_subset _ _).trans hJ.1
      · exact insert_subset hc hJ.1

/-- The claim `m2`. -/
theorem certificate :
    (∀ (D : Finset α) (c : α), c ∈ D → ∀ r : ℕ,
      -- the switch is undone by itself and changes the parity
      (∀ J, switch c (switch c J) = J ∧ (Even #(switch c J) ↔ Odd #J)) ∧
      -- a set with at most `r` elements has its partner among them, unless it is one of those with
      -- exactly `r` elements that do not contain `c`
      (∀ J ∈ low D r, switch c J ∈ low D r ↔ ¬ (#J = r ∧ c ∉ J)) ∧
      -- the number of those, and the difference that they leave
      #{J ∈ low D r | #J = r ∧ c ∉ J} = (#D - 1).choose r ∧
      (#{J ∈ low D r | Even #J} : ℤ) - #{J ∈ low D r | Odd #J} =
        (-1) ^ r * (#D - 1).choose r) ∧
    -- the sets between `M` and `D`
    (∀ M D : Finset α, M ⊆ D →
      ∑ J ∈ D.powerset with M ⊆ J, (-1 : ℤ) ^ (#J - #M) = if M = D then 1 else 0) := by
  refine ⟨fun D c hc r => ⟨fun J => ⟨switch_twice c J, ?_⟩, fun J hJ => ?_, ?_, ?_⟩,
    fun M D => between⟩
  · rw [switch_even, Nat.not_even_iff_odd]
  · rw [switch_low hc r hJ, alone, mem_filter, and_iff_right (mem_filter.1 hJ).1]
  · rw [← card_alone hc r]
    congr 1
    ext J
    simp only [low, alone, mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.1.le⟩, h.2⟩⟩
  · rw [difference, low_sum hc]

end Arche.Developments.WhatOverlaps.Claim2

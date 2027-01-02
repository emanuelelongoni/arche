import Arche.Lessons.Astra.PermutationsClassSplitting1.Shared

namespace Arche.Lessons.Astra.PermutationsClassSplitting1.Numerals

open Arche.Lessons.CertFour.PermSmall.Shared Shared

private def parts8 : Multiset ℕ := {2,2,2,2,3,3,4,4,5,6,7,8}

private def candidates : Finset (Multiset ℕ) :=
  {0, {2}, {2,2}, {2,2,2}, {2,2,2,2}, {2,2,3}, {2,2,4},
    {2,3}, {2,3,3}, {2,4}, {2,5}, {2,6}, {3}, {3,3}, {3,4},
    {3,5}, {4}, {4,4}, {5}, {6}, {7}, {8}}

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2400000 in
private theorem complete (m : Multiset ℕ) (h : m.sum ≤ 8) (h2 : ∀ a ∈ m, 2 ≤ a) :
    m ∈ candidates := by
  have hm : m ∈ parts8.powerset := by
    rw [Multiset.mem_powerset, Multiset.le_iff_count]
    intro a
    have b : m.count a * a ≤ m.sum := by
      obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp
        (Multiset.le_count_iff_replicate_le.mp (le_refl (m.count a)))
      have := congrArg Multiset.sum ht
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this
      omega
    by_cases ha : a ∈ m
    · have a2 := h2 a ha
      have a8 : a ≤ 8 := (Multiset.single_le_sum (fun _ _ => Nat.zero_le _) a ha).trans h
      interval_cases a <;> simp [parts8] <;> omega
    · rw [Multiset.count_eq_zero_of_notMem ha]; exact Nat.zero_le _
  clear h2
  revert h
  revert hm
  revert m
  decide +kernel

private theorem count (n : ℕ) (hn : n ≤ 8) (P : Multiset ℕ → Prop) [DecidablePred P] :
    Nat.card {m : Multiset ℕ // (m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a) ∧ P m} =
      (candidates.filter fun m => (m.sum ≤ n ∧ ∀ a ∈ m, 2 ≤ a) ∧ P m).card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro m
  rw [Finset.mem_filter]
  exact ⟨fun h => ⟨complete m (h.1.1.trans hn) h.1.2, h⟩, And.right⟩

set_option maxHeartbeats 800000 in
theorem numerals : ∀ i : Fin 7,
    e (i.val + 2) = (![1,2,3,4,6,8,12] : Fin 7 → ℕ) i ∧
    d (i.val + 2) = (![0,1,1,1,1,1,2] : Fin 7 → ℕ) i ∧
    e (i.val + 2) + d (i.val + 2) = (![1,3,4,5,7,9,14] : Fin 7 → ℕ) i := by
  intro i
  unfold e d
  rw [count _ (by omega) (fun m => Even (m.sum + m.card)),
      count _ (by omega) (DistinctOdd (i.val + 2))]
  revert i
  decide +kernel

end Arche.Lessons.Astra.PermutationsClassSplitting1.Numerals

import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials2.Factorials
open Finset

/-- Every term from the cutoff vanishes, so the displayed residue holds
for every partial sum with at least that many terms. -/
def Answer (m cutoff r : ℕ) : Prop :=
  (∀ k ≥ cutoff, k.factorial • (1 : ZMod m) = 0) ∧
  ∀ n ≥ cutoff, (∑ k ∈ range n, k.factorial • (1 : ZMod m)).val = r

lemma answer (m cutoff r : ℕ) (hd : m ∣ cutoff.factorial)
    (hs : (∑ k ∈ range cutoff, k.factorial • (1 : ZMod m)).val = r) :
    Answer m cutoff r := by
  have hz (k : ℕ) (hk : cutoff ≤ k) : k.factorial • (1 : ZMod m) = 0 := by
    rw [Nat.smul_one_eq_cast, ZMod.natCast_eq_zero_iff]
    exact hd.trans (Nat.factorial_dvd_factorial hk)
  refine ⟨hz, fun n hn => ?_⟩
  rw [← sum_subset (range_mono hn)]
  · exact hs
  · intro k _ hk
    exact hz k (le_of_not_gt (mt mem_range.mpr hk))

theorem certificate : Answer 8 4 2 ∧ Answer 3 3 1 ∧ Answer 15 5 4 := by
  refine ⟨answer _ _ _ (by decide) ?_, answer _ _ _ (by decide) ?_,
    answer _ _ _ (by decide) ?_⟩ <;>
    simp only [sum_range_succ, sum_range_zero] <;> decide

end Arche.Lessons.Astra.ClaimsDevModScalarsRulesEndlessFactorials2.Factorials

import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevProbEvidenceDualityBehindACurtain2.Tickets

open Finset

/-- Uniform draw without replacement. The largest label is at most five
exactly when every ticket drawn belongs to the first five. -/
def chance (N k : ℕ) : ℚ :=
  let samples := (Icc 1 N).powersetCard k
  ((samples.filter fun s => s ⊆ Icc 1 5).card : ℚ) / samples.card

lemma count_samples {N : ℕ} (h : 5 ≤ N) (k : ℕ) :
    chance N k = (Nat.choose 5 k : ℚ) / N.choose k := by
  have sub : Icc 1 5 ⊆ Icc 1 N := Icc_subset_Icc le_rfl h
  have event : ((Icc 1 N).powersetCard k).filter (fun s => s ⊆ Icc 1 5) =
      (Icc 1 5).powersetCard k := by
    ext s
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans sub, h.2⟩, h.1⟩⟩
  simp [chance, event]

theorem read_the_column :
    (∀ N : ℕ, 5 ≤ N →
      chance N 1 = 5 / N ∧ (1/20 < chance N 1 ↔ N < 100) ∧
      chance N 2 = 20 / (N * (N - 1) : ℕ) ∧
      (1/20 < chance N 2 ↔ N * (N - 1) < 400) ∧
      (N * (N - 1) < 400 ↔ N ≤ 20)) ∧
    IsGreatest {N : ℕ | 5 ≤ N ∧ 1/20 < chance N 1} 99 ∧
    IsGreatest {N : ℕ | 5 ≤ N ∧ 1/20 < chance N 2} 20 := by
  have one (N : ℕ) (h : 5 ≤ N) : chance N 1 = 5 / N := by
    simp [count_samples h]
  have two (N : ℕ) (h : 5 ≤ N) : chance N 2 = 20 / (N * (N - 1) : ℕ) := by
    rw [count_samples h, ← Nat.two_mul_choose_two, Nat.cast_mul, Nat.cast_ofNat,
      show Nat.choose 5 2 = 10 by decide]
    norm_num
    ring
  have oneTest (N : ℕ) (h : 5 ≤ N) : 1/20 < chance N 1 ↔ N < 100 := by
    have pos : 0 < N := by omega
    rw [one N h, div_lt_div_iff₀ (by norm_num) (by positivity)]
    norm_num
  have twoTest (N : ℕ) (h : 5 ≤ N) : 1/20 < chance N 2 ↔ N * (N - 1) < 400 := by
    have pos : 0 < N * (N - 1) := Nat.mul_pos (by omega) (by omega)
    rw [two N h, div_lt_div_iff₀ (by norm_num) (by exact_mod_cast pos)]
    norm_num
    norm_cast
  have cutoff (N : ℕ) : N * (N - 1) < 400 ↔ N ≤ 20 := by
    constructor
    · intro small
      by_contra! h
      have big : 21 * 20 ≤ N * (N - 1) := Nat.mul_le_mul h (by omega)
      omega
    · intro h
      exact lt_of_le_of_lt (Nat.mul_le_mul h (show N - 1 ≤ 19 by omega)) (by decide)
  refine ⟨fun N h => ⟨one N h, oneTest N h, two N h, twoTest N h, cutoff N⟩,
    ⟨⟨by decide, (oneTest 99 (by decide)).mpr (by decide)⟩, ?_⟩,
    ⟨⟨by decide, (twoTest 20 (by decide)).mpr (by decide)⟩, ?_⟩⟩
  · intro N h
    exact Nat.le_of_lt_succ ((oneTest N h.1).mp h.2)
  · intro N h
    exact (cutoff N).mp ((twoTest N h.1).mp h.2)

end Arche.Lessons.Astra.ClaimsDevProbEvidenceDualityBehindACurtain2.Tickets

import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSeriesStirlingPackOfCards1.Table

def B : ℕ → ℚ
  | 1 => 1/6
  | 2 => -1/30
  | 3 => 1/42
  | 4 => -1/30
  | 5 => 5/66
  | 6 => -691/2730
  | 7 => 7/6
  | 8 => -3617/510
  | 9 => 43867/798
  | 10 => -174611/330
  | 11 => 854513/138
  | 12 => -236364091/2730
  | 13 => 8553103/6
  | 14 => -23749461029/870
  | 15 => 8615841276005/14322
  | _ => 0

private def candidate (k : ℕ) : ℚ :=
  if k = 0 then 1 else if k = 1 then -1/2 else if k%2 = 0 then B (k/2) else 0

private def checkSum (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | k+1 => checkSum n k + (↑(n.descFactorial k / k.factorial) : ℚ) * candidate k

set_option maxHeartbeats 1400000 in
private theorem checked : ∀ i : Fin 31,
    checkSum (i.val+1) (i.val+1) = if i.val + 1 = 1 then 1 else 0 := by
  decide +kernel

private theorem sum_eq (n k : ℕ) :
    checkSum n k = ∑ i ∈ Finset.range k, (n.choose i : ℚ) * candidate i := by
  induction k with
  | zero => simp [checkSum]
  | succ k ih => rw [checkSum, ih, Finset.sum_range_succ, Nat.choose_eq_descFactorial_div_factorial]

private theorem matches_table (n : ℕ) (hn : n ≤ 30) : bernoulli n = candidate n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := checked ⟨n, by omega⟩
    dsimp only at h
    rw [sum_eq, ← sum_bernoulli, Finset.sum_range_succ, Finset.sum_range_succ,
      Nat.choose_succ_self_right] at h
    have e : (∑ k ∈ Finset.range n, ((n+1).choose k : ℚ) * candidate k) =
        ∑ k ∈ Finset.range n, ((n+1).choose k : ℚ) * bernoulli k := by
      apply Finset.sum_congr rfl
      intro k hk
      have lt := Finset.mem_range.mp hk
      rw [ih k lt (by omega)]
    rw [e, add_right_inj] at h
    exact mul_left_cancel₀ (by positivity : ((n+1:ℕ) : ℚ) ≠ 0) h.symm

theorem table (j : ℕ) (hj : 1 ≤ j) (hu : j ≤ 15) : bernoulli (2*j) = B j := by
  rw [matches_table _ (by omega), candidate, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.mul_div_cancel_left _ (by decide)]

end Arche.Lessons.Astra.ClaimsDevAnaSeriesStirlingPackOfCards1.Table

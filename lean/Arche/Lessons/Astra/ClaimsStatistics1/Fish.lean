import Mathlib
noncomputable section
namespace Arche.Lessons.Astra.ClaimsStatistics1.Fish

def L (n : ℕ) : ℝ := ((100:ℕ).choose 15:ℝ) * (n-100).choose 45 / n.choose 60

lemma step (n : ℕ) (hn : 145 ≤ n) :
    L (n+1) * ((n:ℝ)-144) * (n+1) = L n * (n-99) * (n-59:ℝ) := by
  have aux (m k : ℕ) (h : k ≤ m) :
      ((m+1).choose k : ℝ) * (m+1-k:ℝ) = m.choose k * (m+1:ℝ) := by
    have e := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq m k).symm
    push_cast [Nat.cast_sub (show k ≤ m+1 by omega)] at e
    exact e
  have a := aux (n-100) 45 (by omega)
  rw [show n-100+1 = n+1-100 by omega, Nat.cast_sub (by omega : 100 ≤ n)] at a
  push_cast at a
  have b := aux n 60 (by omega)
  push_cast at b
  have p := Nat.choose_pos (show 60 ≤ n by omega)
  have q := Nat.choose_pos (show 60 ≤ n+1 by omega)
  unfold L
  rw [show n+1-100 = n-99 by omega]
  field_simp
  linear_combination ((100:ℕ).choose 15:ℝ) * n.choose 60 * (n+1:ℝ) * a -
    ((100:ℕ).choose 15:ℝ) * (n-100).choose 45 * (n-99:ℝ) * b


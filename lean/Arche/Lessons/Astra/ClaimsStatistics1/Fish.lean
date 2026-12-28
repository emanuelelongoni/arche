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


lemma signs (n : ℕ) (hn : 145 ≤ n) :
    (n < 399 → L n < L (n+1)) ∧ (n = 399 → L n = L (n+1)) ∧
    (399 < n → L (n+1) < L n) := by
  have pos : 0 < L n := by
    have := Nat.choose_pos (by decide : 15 ≤ 100)
    have := Nat.choose_pos (by omega : 45 ≤ n-100)
    have := Nat.choose_pos (by omega : 60 ≤ n)
    unfold L
    positivity
  have p : 0 < ((n:ℝ)-144)*(n+1) := by
    have : 145 ≤ (n:ℝ) := by exact_mod_cast hn
    have : 0 < (n:ℝ)-144 := by linarith
    positivity
  have e := step n hn
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · apply (mul_lt_mul_iff_left₀ p).mp
    have a : (n:ℝ) < 399 := by exact_mod_cast h
    nlinarith
  · apply mul_right_cancel₀ p.ne'
    have a : (n:ℝ) = 399 := by exact_mod_cast h
    rw [a] at e ⊢
    linarith
  · apply (mul_lt_mul_iff_left₀ p).mp
    have a : 399 < (n:ℝ) := by exact_mod_cast h
    nlinarith

theorem certificate : L 399 = L 400 ∧
    ∀ n : ℕ, 145 ≤ n → n ≠ 399 → n ≠ 400 → L n < L 400 := by
  have e := (signs 399 (by decide)).2.1 rfl
  refine ⟨e, fun n hn h₁ h₂ => ?_⟩
  rcases lt_or_ge n 399 with h|h
  · rw [← e]
    have a : n ≤ 398 := by omega
    clear h h₁ h₂
    induction n, a using Nat.decreasingInduction with
    | self => exact (signs _ hn).1 (by omega)
    | of_succ k hk ih => exact ((signs _ hn).1 (by omega)).trans (ih (by omega))
  · have a : 401 ≤ n := by omega
    clear h h₁ h₂ hn
    induction n, a using Nat.le_induction with
    | base => exact (signs 400 (by decide)).2.2 (by decide)
    | succ k hk ih => exact ((signs k (by omega)).2.2 (by omega)).trans ih
end Arche.Lessons.Astra.ClaimsStatistics1.Fish

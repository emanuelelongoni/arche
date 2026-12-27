import Mathlib
open Filter Topology
namespace Arche.Lessons.Astra.ClaimsDevRingGaussHolesWalkToInfinity2.Line

/-- Positive integers divisible by each offset in the nine-term run. -/
def works (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ j : ℕ, 2 ≤ j → j ≤ 10 → j ∣ n

theorem certificate :
    IsLeast {n | works n} 2520 ∧
    (2520 : ℕ) = 2^3 * 3^2 * 5 * 7 ∧
    (∀ n, works n → 2520 ∣ n) ∧
    (∀ n, works n → ∀ j : ℕ, 2 ≤ j → j ≤ 10 →
      j ∣ n + j ∧ j < n + j ∧ ¬ Nat.Prime (n + j)) ∧
    Nat.factorial 10 = 3628800 ∧ works (Nat.factorial 10) ∧
    (∀ k : ℕ, 114 ≤ k → k ≤ 126 → ¬ Nat.Prime k) ∧
    126 < 2520 + 2 ∧ 126 < Nat.factorial 10 + 2 := by
  have divides : ∀ n, works n → 2520 ∣ n := by
    intro n h
    have hd := h.2
    have hdiv := Nat.lcm_dvd (Nat.lcm_dvd (hd 8 (by decide) (by decide))
      (hd 9 (by decide) (by decide))) (Nat.lcm_dvd
      (hd 5 (by decide) (by decide)) (hd 7 (by decide) (by decide)))
    exact hdiv
  refine ⟨⟨⟨by decide, ?_⟩, ?_⟩, by decide, divides, ?_, by decide,
    ⟨by decide, ?_⟩, ?_, by decide, by decide⟩
  · intro j h₁ h₂
    interval_cases j <;> decide
  · intro n hn
    exact Nat.le_of_dvd (show works n from hn).1 (divides n hn)
  · intro n hn j hj hj'
    have hd := dvd_add (hn.2 j hj hj') (dvd_refl j)
    have hp := hn.1
    exact ⟨hd, by omega, Nat.not_prime_of_dvd_of_ne hd (by omega) (by omega)⟩
  · intro j h₁ h₂
    interval_cases j <;> decide
  · intro k h₁ h₂
    interval_cases k <;> norm_num

end Arche.Lessons.Astra.ClaimsDevRingGaussHolesWalkToInfinity2.Line

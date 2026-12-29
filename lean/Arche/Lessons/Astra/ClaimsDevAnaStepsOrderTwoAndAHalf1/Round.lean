import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf1.Round

/-- Each rounding may choose any minimizer over the entire integer grid. -/
def Nearest (x y : ℝ) : Prop :=
  (∃ n : ℤ, y = n / 100000) ∧ ∀ m : ℤ, |x-y| ≤ |x-m/100000|

lemma choose {x y : ℝ} (h : Nearest x y) (m : ℤ)
    (lo : (m:ℝ)/100000 - 1/200000 ≤ x) (hi : x < (m:ℝ)/100000 + 1/200000)
    (tie : x = (m:ℝ)/100000 - 1/200000 → x ≤ y) : y = (m:ℝ)/100000 := by
  obtain ⟨⟨n,rfl⟩,hn⟩ := h
  have cmp := hn m
  rcases lt_trichotomy n m with l|e|g
  · have d : (n:ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m by omega)
    have h₁ := (le_abs_self _).trans cmp
    rcases lo.eq_or_lt with he|hl
    · linarith [tie he.symm]
    · rcases le_total 0 (x - (m:ℝ)/100000) with h|h
      · rw [abs_of_nonneg h] at h₁
        linarith
      · rw [abs_of_nonpos h] at h₁
        linarith
  · rw [e]
  · have d : (m:ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
    have h₁ := (neg_le_abs _).trans cmp
    rcases le_total 0 (x - (m:ℝ)/100000) with h|h
    · rw [abs_of_nonneg h] at h₁
      linarith
    · rw [abs_of_nonpos h] at h₁
      linarith

theorem certificate (z : ℕ → ℝ) (start : z 0 = 1)
    (step : ∀ k < 100000, Nearest (z k + z k / 100000) (z (k+1)))
    (up : ∀ k < 100000, z k = 1.5 → z k + z k / 100000 ≤ z (k+1)) :
    z 50000 = 1.5 ∧ z 100000 = 2.5 := by
  have first (k : ℕ) (hk : k ≤ 50000) : z k = 1 + k/100000 := by
    induction k with
    | zero => simp [start]
    | succ k ih =>
      have prev := ih (by omega)
      have bound : (k:ℝ) < 50000 := by exact_mod_cast (show k < 50000 by omega)
      have kn : 0 ≤ (k:ℝ) := by positivity
      have here := choose (step k (by omega)) (100001 + k)
        (by push_cast; linarith) (by push_cast; linarith) (by push_cast; intro; linarith)
      rw [here]
      push_cast
      ring
  have mid : z 50000 = 1.5 := by rw [first 50000 le_rfl]; norm_num
  have second (k : ℕ) (hk : k ≤ 50000) : z (50000+k) = 1.5 + 2*k/100000 := by
    induction k with
    | zero => simp [mid]
    | succ k ih =>
      have prev := ih (by omega)
      have bound : (k:ℝ) < 50000 := by exact_mod_cast (show k < 50000 by omega)
      have kn : 0 ≤ (k:ℝ) := by positivity
      have here := choose (step (50000+k) (by omega)) (150002 + 2*(k:ℤ))
        (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; intro he; exact up _ (by omega) (by linarith))
      rw [← Nat.add_assoc,here]
      push_cast
      ring
  refine ⟨mid,?_⟩
  have last := second 50000 le_rfl
  norm_num at last ⊢
  exact last

end Arche.Lessons.Astra.ClaimsDevAnaStepsOrderTwoAndAHalf1.Round

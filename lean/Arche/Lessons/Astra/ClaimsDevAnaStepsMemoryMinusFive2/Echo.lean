import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive2.Echo

lemma formula (z : ℕ → ℝ) (hz : z 0 = 0)
    (step : ∀ k, z (k+2) = -4*z (k+1) + 5*z k) :
    ∀ k : ℕ, z k = (1-(-5)^k)/6 * z 1 := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simp [hz]
  | one => ring
  | more k ih jh =>
    rw [step k,jh,ih,pow_succ,pow_succ]
    ring

theorem billion (z : ℕ → ℝ) (hz : z 0 = 0) (h1 : z 1 = 1/10^9)
    (step : ∀ k, z (k+2) = -4*z (k+1) + 5*z k) :
    (∀ k : ℕ, z k = (1-(-5)^k)/6 * z 1) ∧ IsLeast {k | 1 < |z k|} 14 := by
  have f := formula z hz step
  refine ⟨f,?_,?_⟩
  · change 1 < |z 14|
    rw [f 14,h1]
    norm_num
  · intro k hk
    change 1 < |z k| at hk
    by_contra! h
    rw [f k,h1] at hk
    interval_cases k <;> norm_num at hk

/-- The mistake is injected at the same time on both grids, so the
remaining N amplification steps become 2N. -/
theorem half_the_step (N : ℕ) (hN : 0 < N) (K : ℝ) (hK : |(-5:ℝ)^N| = K) :
    K = 5^N ∧ |(-5:ℝ)^(2*N)| = K^2 ∧
    |(-5:ℝ)^(2*N)| ≠ K/16 ∧ |(-5:ℝ)^(2*N)| ≠ K/2 ∧ |(-5:ℝ)^(2*N)| ≠ 2*K ∧
    ∀ e : ℕ → ℝ, (∀ k, e (k+1) = -5*e k) →
      |e N| = K*|e 0| ∧ |e (2*N)| = K^2*|e 0| := by
  have hk : K = 5^N := by simpa [abs_pow] using hK.symm
  have low : 5 ≤ K := by
    rw [hk]
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 5 by norm_num) (show 1 ≤ N from hN)
  have he : |(-5:ℝ)^(2*N)| = K^2 := by rw [mul_comm,pow_mul,abs_pow,hK]
  rw [he]
  refine ⟨hk,rfl,by nlinarith,by nlinarith,by nlinarith,?_⟩
  intro e step
  have closed (k : ℕ) : |e k| = |(-5:ℝ)^k| * |e 0| := by
    induction k with
    | zero => simp
    | succ k ih => rw [step,abs_mul,ih,pow_succ',abs_mul,mul_assoc]
  rw [closed N,closed (2*N),hK,he]
  exact ⟨rfl,rfl⟩

end Arche.Lessons.Astra.ClaimsDevAnaStepsMemoryMinusFive2.Echo
